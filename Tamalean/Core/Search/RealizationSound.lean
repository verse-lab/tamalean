import Tamalean.Core.Search.SolvedFormSound
import Tamalean.Core.Search.Invariant.NoDestructor
import Tamalean.Core.Proof.Sources.DestructorFreeSources
import Tamalean.Core.Normalized.NodeSound
import Tamalean.Engine.Search.SolvedCheck

/-!
# The realization of a solved leaf: what the construction's state and the solved check give

The construction (`SolvedForm.lean`) records, with the trace it builds from a leaf, a time point
for each class of the leaf's slots, and only where it places the class (`Group.placedB`): the
step there is the class's step, of its rule and with its instance's values at the rule's
parameters, or, for a class without a step, it logs the class's actions and concludes what the
class records.  Its state carries this (`Built.Sound.placed`).  The solved check
(`SolvedCheck.lean`) reads the same leaf after its definitions, between the classes of its
slots, with the same instances, the nodes'.  This file proves what the two give together: at a
slot whose class is placed, the trace realizes the leaf's constraints there, under the
construction's valuation (`Constraint.holdsB`).

* **A built trace, position by position** (`getElem?_instances`, `stepB_eq`): every step of a
  built trace is of a rule of the registry, so the trace's rule instances are its steps; and a
  step of a trace that replays fires in the state before it, which holds its premises
  (`premise_mem_stateAtD`).
* **Evaluation reads a pattern after the definitions** (`eval_valuation`, `evalT_eq_of_resFact`,
  `eval_eq_of_equated`): the valuation of a leaf is that of what its definitions resolve each
  metavariable to, so two patterns the check finds equal after the definitions, or equal as open
  terms over a structural carrier without destructors, have one value.  And a sort condition the
  check finds met holds (`condB_of_sortMet`), on a carrier whose constructors are structural,
  where normalization fixes names.
* **The instances of one class**: the check's view has every node of the certificate as a step
  (`View.mem_steps_of_mem_nodes`), and its condition on classes and instances makes any two of a
  class one rule, with parameters of one value (`SolvedBuilt.evalInst`).  So on a leaf that passes
  it, the construction adds no equation between the instances of one step
  (`instanceEquations_eq_nil`), and reads the leaf as the check does.
* **The constraints at a placed class** (`SolvedBuilt`, the facts a solved leaf and its built
  trace give): its nodes, premises and conclusions are the step's at its time point
  (`SolvedBuilt.holdsB_node`, `holdsB_premiseAt`, `holdsB_frPremise`, `holdsB_conclusionAt`),
  the step there logs the actions it observes (`holdsB_action`), its facts in the state at a
  class with a step are in the state there (`holdsB_factInState`), and its sort conditions hold
  (`holdsB_termCondition`).  The realization the construction records reads its values and its
  time points off the state (`Built.realization_tv`, `Built.realization_iv`).
-/

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search Tamalean.Core.Witness

variable {Sig : GProtocolSignature}

/-! ## A built trace, position by position -/

section Trace

variable {registry : GRuleRegistry Sig}

/-- **The rule instances of a witness whose steps are all of rules of the registry are its
steps**, position by position. -/
theorem getElem?_instances {w : List (StepD Sig)}
    (hw : ∀ st ∈ w, (registry.rules[st.rule]?).isSome = true) :
    ∀ k, (instances registry w)[k]? =
      (stepRuleAt? registry w k).map fun p => (p.1, p.2.valuation) := by
  induction w with
  | nil => intro k; simp [instances, stepRuleAt?]
  | cons st w ih =>
      intro k
      obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp (hw st List.mem_cons_self)
      have ih' := ih fun x hx => hw x (List.mem_cons_of_mem _ hx)
      have hcons : instances registry (st :: w) = (r, st.valuation) :: instances registry w := by
        simp [instances, hr]
      cases k with
      | zero => simp [hcons, stepRuleAt?, hr]
      | succ k =>
          rw [hcons, List.getElem?_cons_succ, ih' k]
          simp [stepRuleAt?]

/-- **What `stepB` reads at a position of such a witness** is the step there, with its rule. -/
theorem stepB_eq {w : List (StepD Sig)} (hw : ∀ st ∈ w, (registry.rules[st.rule]?).isSome = true)
    {k : Nat} {r : GLawfulProtocolRule Sig} {st : StepD Sig}
    (h : stepRuleAt? registry w k = some (r, st))
    (test : GLawfulProtocolRule Sig → Sig.TermValuation → Bool) :
    stepB registry w k test = test r st.valuation := by
  simp [stepB, getElem?_instances hw k, h]

/-- The step at a position is at a position of the witness. -/
theorem lt_length_of_stepRuleAt? {w : List (StepD Sig)} {k : Nat}
    {x : GLawfulProtocolRule Sig × StepD Sig} (h : stepRuleAt? registry w k = some x) :
    k < w.length := by
  unfold stepRuleAt? at h
  cases hw : w[k]? with
  | none => simp [hw] at h
  | some _ => exact (List.getElem?_eq_some_iff.mp hw).1

/-- **A step of a witness that replays fires in the state of the replay before it.** -/
theorem fires_of_replayFromD :
    ∀ (w : List (StepD Sig)) (s : StateD Sig) (k : Nat) {r : GLawfulProtocolRule Sig}
      {st : StepD Sig}, (replayFromD registry s w).isSome = true →
      stepRuleAt? registry w k = some (r, st) →
      ∃ S S', (statesFromD registry s w)[k]? = some S ∧
        fireD registry.theory S r st.valuation = some S'
  | [], _, _, _, _, _, h => by simp [stepRuleAt?] at h
  | st₀ :: w, s, k, r, st, hrep, h => by
      simp only [replayFromD] at hrep
      split at hrep
      · simp at hrep
      · rename_i r₀ hr₀
        split at hrep
        · rename_i s' hf
          cases k with
          | zero =>
              simp only [stepRuleAt?, List.getElem?_cons_zero, Option.bind_some, hr₀,
                Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨s, s', by simp [statesFromD], hf⟩
          | succ k =>
              have h' : stepRuleAt? registry w k = some (r, st) := by
                simpa [stepRuleAt?] using h
              obtain ⟨S, S', hS, hS'⟩ := fires_of_replayFromD w s' k hrep h'
              exact ⟨S, S', by simp [statesFromD, hr₀, hf, hS], hS'⟩
        · simp at hrep

/-- **A premise of a step that fires is in the state it fires in.** -/
theorem premise_mem_of_fireD {T : GTheory Sig} {S S' : StateD Sig} {r : GLawfulProtocolRule Sig}
    {ρ : Sig.TermValuation} {f : GFact Sig} (h : fireD T S r ρ = some S')
    (hf : f ∈ premisesOf T r ρ) : (S.linear.contains f || S.persistent.contains f) = true := by
  unfold fireD at h
  split at h
  · rename_i hfires
    simp only [firesB, Bool.and_eq_true, List.all_eq_true] at hfires
    obtain ⟨⟨-, hpers⟩, hlin⟩ := hfires
    cases hp : f.isPersistent
    · -- a linear premise: the state has as many as the step consumes, so at least one
      have hl : f ∈ linearOf (premisesOf T r ρ) := List.mem_filter.mpr ⟨hf, by simp [hp]⟩
      simp only [subMultisetB, List.all_eq_true, decide_eq_true_eq] at hlin
      have hc := hlin f hl
      have h1 : 0 < (linearOf (premisesOf T r ρ)).count f := List.count_pos_iff.mpr hl
      have : f ∈ S.linear := List.count_pos_iff.mp (by omega)
      simp [this]
    · rw [hpers f (List.mem_filter.mpr ⟨hf, hp⟩), Bool.or_true]
  · cases h

/-- **A premise of a step of a built trace is in the state at its position**, as `factInState`
reads it. -/
theorem premise_mem_stateAtD {w : List (StepD Sig)} {S₀ : StateD Sig}
    (hrep : replayD registry w = some S₀) {k : Nat} {r : GLawfulProtocolRule Sig}
    {st : StepD Sig} (h : stepRuleAt? registry w k = some (r, st)) {f : GFact Sig}
    (hf : f ∈ premisesOf registry.theory r st.valuation) :
    ∃ S, stateAtD registry w k = some S ∧
      (S.linear.contains f || S.persistent.contains f) = true := by
  obtain ⟨S, S', hS, hfire⟩ := fires_of_replayFromD w ⟨[], []⟩ k
    (by simp [replayD] at hrep; simp [hrep]) h
  refine ⟨S, ?_, premise_mem_of_fireD hfire hf⟩
  unfold stateAtD
  rw [Nat.min_eq_left (Nat.le_of_lt (lt_length_of_stepRuleAt? h))]
  exact hS

end Trace

/-! ## Evaluation reads a pattern after the definitions -/

/-- **Evaluating what the definitions resolve a pattern to** is evaluating the pattern under
what they resolve its metavariables to (`resolveN_eq_subst`). -/
theorem eval_resolveN (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (p : Sig.GTermPattern) (θ : Sig.TermValuation) :
    (resolveN defs n p).eval θ = p.eval fun m => (resolveN defs n (.metaVar m)).eval θ := by
  rw [resolveN_eq_subst, GTermPattern.eval_subst]

section Valuation

variable (registry : GRuleRegistry Sig) (ctx : Ctx Sig)

/-- **A pattern under the valuation of a leaf** is what the leaf's definitions resolve it to,
under the names of the variables they leave open. -/
theorem eval_valuation (p : Sig.GTermPattern) :
    p.eval (valuation registry ctx) =
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) p).eval
        (openNames registry ctx) := by
  rw [eval_resolveN]
  rfl

/-- **A fact pattern under the valuation of a leaf** is the fact the definitions resolve it to
(`resolveFact`, a substitution), under the names of the open variables. -/
theorem fact_eval_valuation (F : GFactPattern Sig) :
    F.eval (valuation registry ctx) =
      (resolveFact (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        F).eval (openNames registry ctx) := by
  rw [resolveFact, GFactPattern.eval_subst]
  rfl

/-- **An action pattern under the valuation of a leaf** is the action the definitions resolve it
to (`resolveAct`), under the names of the open variables. -/
theorem act_eval_valuation (A : GActionPattern Sig) :
    A.eval (valuation registry ctx) =
      (resolveAct (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        A).eval (openNames registry ctx) := by
  rw [resolveAct_eq_subst, GActionPattern.eval_subst]
  rfl

end Valuation

/-- **Two patterns the solved check finds equal after the definitions have one value** under the
construction's valuation, the valuation of the context the check reads. -/
theorem eval_eq_of_res {registry : GRuleRegistry Sig} {read : Ctx Sig} {cert : Certificate Sig}
    {p q : Sig.GTermPattern} (h : (View.of registry read cert).res p =
      (View.of registry read cert).res q) :
    p.eval (valuation registry read) = q.eval (valuation registry read) := by
  rw [eval_valuation, eval_valuation]
  exact congrArg (·.eval (openNames registry read)) h

/-- **Two facts the solved check finds equal after the definitions have one value** under the
construction's valuation. -/
theorem evalT_eq_of_resFact {registry : GRuleRegistry Sig} {read : Ctx Sig}
    {cert : Certificate Sig} {F G : GFactPattern Sig}
    (h : (View.of registry read cert).resFact F = (View.of registry read cert).resFact G) :
    F.evalT registry.theory (valuation registry read) =
      G.evalT registry.theory (valuation registry read) := by
  unfold GFactPattern.evalT
  rw [fact_eval_valuation, fact_eval_valuation]
  exact congrArg (fun F => registry.theory.normFact (F.eval (openNames registry read))) h

/-- **Two patterns without destructors that the solved check equates** (`Search.equated`: one
pattern after the definitions, or equal as open terms) have one value under the construction's
valuation, over a structural carrier (`eval_eq_of_openEq`). -/
theorem eval_eq_of_equated {registry : GRuleRegistry Sig} {read : Ctx Sig}
    (hT : registry.theory.constructorStructural = true) (hnd : NoDestructor read)
    {a b : Sig.GTermPattern} (ha : a.constructorOnly = true) (hb : b.constructorOnly = true)
    (h : equated registry (ctxDefs registry.theory read)
      ((ctxDefs registry.theory read).length + 1) a b = true) :
    a.eval (valuation registry read) = b.eval (valuation registry read) := by
  rw [eval_valuation, eval_valuation]
  simp only [equated, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rw [h]
  · exact eval_eq_of_openEq hT (hnd.resolveN registry.theory _ ha)
      (hnd.resolveN registry.theory _ hb) h _

/-- `Search.equated` is symmetric. -/
theorem equated_comm {registry : GRuleRegistry Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {k : Nat} {a b : Sig.GTermPattern} (h : equated registry defs k a b = true) :
    equated registry defs k b a = true := by
  simp only [equated, openEq, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at h ⊢
  rcases h with h | h
  · exact .inl h.symm
  · exact .inr (by rw [Nat.max_comm]; exact h.symm)

/-- **A sort condition the solved check finds met holds** under the construction's valuation, on
a carrier whose constructors are structural: what its term resolves to is a name of its sort, or
a variable the valuation gives a name of that sort. -/
theorem condB_of_sortMet {registry : GRuleRegistry Sig} {read : Ctx Sig} {cert : Certificate Sig}
    (hs : registry.theory.constructorStructural = true)
    {c : GTermCondition Sig.toGTermSignature} (h : sortMet (View.of registry read cert) c = true) :
    condB registry.theory (valuation registry read) c = true := by
  obtain ⟨hfr, hco, -⟩ := registry.theory.constructorStructural_sound hs
  cases c with
  | isFresh p =>
      simp only [sortMet, View.res, View.of] at h
      simp only [condB, eval_valuation]
      split at h
      · rename_i m hm
        rw [hm]
        simp only [GTermPattern.eval_metaVar, openNames]
        rw [List.idxOf?_eq_none_iff.mpr (by simpa using h)]
        simp [hfr]
      · rename_i n hn
        rw [hn]
        simp [hfr]
      · cases h
  | isConst p =>
      simp only [sortMet, View.res, View.of] at h
      simp only [condB, eval_valuation]
      split at h
      · rename_i m hm
        rw [hm]
        simp only [GTermPattern.eval_metaVar, openNames]
        obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp
          (List.isSome_idxOf?.mpr (List.contains_iff_mem.mp h))
        rw [hi]
        simp [hco]
      · rename_i n hn
        rw [hn]
        simp [hco]
      · cases h

/-- A sort condition holds under two valuations that agree on its term's metavariables. -/
theorem condB_congr {T : GTheory Sig} {tv₁ tv₂ : Sig.TermValuation}
    {c : GTermCondition Sig.toGTermSignature} (h : ∀ m ∈ c.metas, tv₁ m = tv₂ m) :
    condB T tv₁ c = condB T tv₂ c := by
  cases c with
  | isFresh p => simp only [condB, GTermPattern.eval_congr p h]
  | isConst p => simp only [condB, GTermPattern.eval_congr p h]

/-- Two lists of one length whose elements, position by position, have one image have one
image. -/
theorem map_eq_of_zip {α β : Type} {f : α → β} :
    ∀ {as bs : List α}, as.length = bs.length → (∀ e ∈ as.zip bs, f e.1 = f e.2) →
      as.map f = bs.map f
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: as, b :: bs, hl, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨h (a, b) (by simp), map_eq_of_zip hl fun e he => h e (by simp [he])⟩

/-- **Two actions whose arguments `actionArgEquations` pairs, each pair of one value, are one
action.** -/
theorem eval_eq_of_actionArgEquations {A B : GActionPattern Sig}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} (h : actionArgEquations A B = some eqs)
    {θ : Sig.TermValuation} (he : ∀ e ∈ eqs, e.1.eval θ = e.2.eval θ) :
    A.eval θ = B.eval θ := by
  cases A <;> cases B <;> simp only [actionArgEquations, reduceCtorEq] at h
  all_goals try
    (cases h
     simp only [GActionPattern.eval]
     rw [he _ List.mem_cons_self])
  case ProtoAction.ProtoAction s as t bs =>
    split at h
    · rename_i hst
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hst
      obtain ⟨rfl, hlen⟩ := hst
      cases h
      simp only [GActionPattern.eval, GAction.ProtoAction.injEq, true_and]
      exact map_eq_of_zip hlen he
    · cases h

/-! ## The classes the construction assembles -/

section Classes

/-- What the fold of `dedupSteps` keeps is what it started with, or a step it read. -/
theorem mem_foldl_keepFirst {T : GTheory Sig} :
    ∀ (l acc : List (Nat × GLawfulProtocolRule Sig × StepD Sig))
      (y : Nat × GLawfulProtocolRule Sig × StepD Sig),
      y ∈ l.foldl (keepFirst T) acc → y ∈ acc ∨ y ∈ l
  | [], _, _, h => .inl h
  | a :: l, acc, y, h => by
      rw [List.foldl_cons] at h
      rcases mem_foldl_keepFirst l _ y h with h | h
      · unfold keepFirst at h
        split at h
        · exact .inl h
        · rcases List.mem_append.mp h with h | h
          · exact .inl h
          · exact .inr (List.mem_singleton.mp h ▸ List.mem_cons_self)
      · exact .inr (List.mem_cons_of_mem _ h)

/-- The fold of `dedupSteps` keeps what it kept. -/
theorem mem_foldl_keepFirst_of_mem {T : GTheory Sig} :
    ∀ (l acc : List (Nat × GLawfulProtocolRule Sig × StepD Sig))
      (y : Nat × GLawfulProtocolRule Sig × StepD Sig), y ∈ acc → y ∈ l.foldl (keepFirst T) acc
  | [], _, _, h => h
  | a :: l, acc, y, h => by
      rw [List.foldl_cons]
      refine mem_foldl_keepFirst_of_mem l _ y ?_
      unfold keepFirst
      split
      · exact h
      · exact List.mem_append_left _ h

theorem sameStep_self (T : GTheory Sig) (lr : GLawfulProtocolRule Sig) (a : StepD Sig) :
    sameStep T lr a a = true := by
  simp [sameStep]

/-- **Every step of a class is one instance with a step `dedupSteps` keeps**, of its rule. -/
theorem exists_mem_foldl_keepFirst {T : GTheory Sig} :
    ∀ (l acc : List (Nat × GLawfulProtocolRule Sig × StepD Sig))
      (x : Nat × GLawfulProtocolRule Sig × StepD Sig), x ∈ l →
      ∃ y ∈ l.foldl (keepFirst T) acc, y.2.1 = x.2.1 ∧ sameStep T x.2.1 y.2.2 x.2.2 = true
  | [], _, _, h => absurd h List.not_mem_nil
  | a :: l, acc, x, h => by
      rw [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | h
      · unfold keepFirst
        split
        · rename_i hany
          obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp hany
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hyx
          exact ⟨y, mem_foldl_keepFirst_of_mem l acc y hy, hyx.1, hyx.2⟩
        · exact ⟨x, mem_foldl_keepFirst_of_mem l _ x
            (List.mem_append_right _ (List.mem_singleton_self _)), rfl, sameStep_self _ _ _⟩
      · exact exists_mem_foldl_keepFirst l _ x h

theorem mem_of_mem_dedupSteps {T : GTheory Sig}
    {mine : List (Nat × GLawfulProtocolRule Sig × StepD Sig)}
    {y : Nat × GLawfulProtocolRule Sig × StepD Sig} (h : y ∈ dedupSteps T mine) : y ∈ mine :=
  (mem_foldl_keepFirst mine [] y h).elim (fun h => absurd h List.not_mem_nil) id

theorem exists_mem_dedupSteps {T : GTheory Sig}
    {mine : List (Nat × GLawfulProtocolRule Sig × StepD Sig)}
    {x : Nat × GLawfulProtocolRule Sig × StepD Sig} (h : x ∈ mine) :
    ∃ y ∈ dedupSteps T mine, y.2.1 = x.2.1 ∧ sameStep T x.2.1 y.2.2 x.2.2 = true :=
  exists_mem_foldl_keepFirst mine [] x h

/-- What `mapExcept` returns is what `f` returns on each element, one for one. -/
theorem mapExcept_ok {α β : Type} {f : α → Except String β} :
    ∀ {l : List α} {l' : List β}, mapExcept f l = .ok l' →
      (∀ a ∈ l, ∃ b ∈ l', f a = .ok b) ∧ (∀ b ∈ l', ∃ a ∈ l, f a = .ok b)
  | [], l', h => by
      simp only [mapExcept, Except.ok.injEq] at h
      subst h
      simp
  | a :: l, l', h => by
      simp only [mapExcept] at h
      split at h
      · rename_i b bs hb hbs
        simp only [Except.ok.injEq] at h
        subst h
        obtain ⟨h₁, h₂⟩ := mapExcept_ok hbs
        refine ⟨fun x hx => ?_, fun y hy => ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ⟨b, List.mem_cons_self, hb⟩
          · obtain ⟨c, hc, hfc⟩ := h₁ x hx
            exact ⟨c, List.mem_cons_of_mem _ hc, hfc⟩
        · rcases List.mem_cons.mp hy with rfl | hy
          · exact ⟨a, List.mem_cons_self, hb⟩
          · obtain ⟨c, hc, hfc⟩ := h₂ y hy
            exact ⟨c, List.mem_cons_of_mem _ hc, hfc⟩
      all_goals cases h

variable {registry : GRuleRegistry Sig}

/-- **The classes of a context**, as `groups` computes them: one for each class of its slots,
with the steps of its `ruleAt`s. -/
theorem groups_eq {ctx : Ctx Sig} {cert : Certificate Sig} {tv : Sig.TermValuation}
    {gs : List (Group Sig)} (h : groups registry ctx cert tv = .ok gs) :
    ∃ nodes, mapExcept (ruledStep registry cert tv) (ruledSlots ctx) = .ok nodes ∧
      gs = (classReps ctx (slotClasses ctx)).map
        (Group.of registry.theory ctx (slotClasses ctx) tv nodes) := by
  unfold groups at h
  cases hm : mapExcept (ruledStep registry cert tv) (ruledSlots ctx) with
  | error e => simp [hm, Except.map] at h
  | ok nodes =>
      simp only [hm, Except.map, Except.ok.injEq] at h
      exact ⟨nodes, rfl, h.symm⟩

/-- The instance `nodeAt` finds is one of the certificate, at the slot, of the rule. -/
theorem nodeAt_mem {cert : Certificate Sig} {lr : GLawfulProtocolRule Sig} {s : TimeMetaId}
    {n : Node Sig} (h : nodeAt cert lr s = some n) : n ∈ cert.nodes ∧ n.slot = s ∧ n.rule = lr := by
  unfold nodeAt at h
  have := List.find?_some h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  exact ⟨List.mem_of_find?_eq_some h, this.1, this.2⟩

/-- **The step of a `ruleAt`**: its rule, at its index in the registry, with the values of the
instance `nodeAt` finds. -/
theorem ruledStep_eq {cert : Certificate Sig} {tv : Sig.TermValuation}
    {lr : GLawfulProtocolRule Sig} {s : TimeMetaId} {x : Nat × GLawfulProtocolRule Sig × StepD Sig}
    (h : ruledStep registry cert tv (lr, s) = .ok x) :
    ∃ n i, nodeAt cert lr s = some n ∧ registry.rules[i]? = some lr ∧
      x = (s.val, lr, ⟨i, n.params.map (·.eval tv)⟩) := by
  simp only [ruledStep] at h
  cases hn : nodeAt cert lr s with
  | none => simp [hn] at h
  | some n =>
      cases hi : registry.rules.findIdx? (decide <| · = lr) with
      | none => simp [hn, hi] at h
      | some i =>
          simp only [hn, hi, Except.ok.injEq] at h
          obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
          simp only [decide_eq_true_eq] at hp
          exact ⟨n, i, rfl, by rw [List.getElem?_eq_getElem hlt, hp], h.symm⟩

end Classes

/-! ## The instances the solved check reads -/

section View

variable {registry : GRuleRegistry Sig}

/-- **Every node of the certificate is a step the check reads**, with the class of its slot. -/
theorem View.mem_steps_of_mem_nodes {ctx : Ctx Sig} {cert : Certificate Sig} {n : Node Sig}
    (hn : n ∈ cert.nodes) :
    (classRep (slotClasses ctx) n.slot.val, n.rule, n.slot, n) ∈
      (View.of registry ctx cert).steps := by
  simp only [View.of, View.instances, List.map_map, List.mem_map, List.mem_reverse,
    Function.comp_def]
  exact ⟨n, hn, rfl⟩

/-- **A step the check reads is a node of the certificate**, at its slot and of its rule. -/
theorem View.mem_nodes_of_mem_steps {ctx : Ctx Sig} {cert : Certificate Sig}
    {e : Nat × GLawfulProtocolRule Sig × TimeMetaId × Node Sig}
    (he : e ∈ (View.of registry ctx cert).steps) :
    e.2.2.2 ∈ cert.nodes ∧ e.2.1 = e.2.2.2.rule ∧ e.2.2.1 = e.2.2.2.slot ∧
      e.1 = classRep (slotClasses ctx) e.2.2.2.slot.val := by
  simp only [View.of, View.instances, List.map_map, List.mem_map, List.mem_reverse,
    Function.comp_def] at he
  obtain ⟨n, hn, rfl⟩ := he
  exact ⟨hn, rfl, rfl, rfl⟩

/-- Two elements at two positions of a list are an unordered pair of it, in one order. -/
theorem mem_unorderedPairs_of_ne {α : Type} :
    ∀ {l : List α} {x y : α}, x ∈ l → y ∈ l → x ≠ y →
      (x, y) ∈ unorderedPairs l ∨ (y, x) ∈ unorderedPairs l
  | [], _, _, hx, _, _ => absurd hx List.not_mem_nil
  | z :: l, x, y, hx, hy, hne => by
      simp only [unorderedPairs, List.mem_append, List.mem_map, Prod.mk.injEq]
      rcases List.mem_cons.mp hx with hxz | hxl
      · rcases List.mem_cons.mp hy with hyz | hyl
        · exact absurd (hxz.trans hyz.symm) hne
        · subst hxz
          exact .inl (.inl ⟨y, hyl, rfl, rfl⟩)
      · rcases List.mem_cons.mp hy with hyz | hyl
        · subst hyz
          exact .inr (.inl ⟨x, hxl, rfl, rfl⟩)
        · rcases mem_unorderedPairs_of_ne hxl hyl hne with h | h
          · exact .inl (.inr h)
          · exact .inr (.inr h)

/-- **Two steps the check reads in one class**, after the condition on classes: one rule, and
one instance after the definitions, parameter by parameter, in one order of the two. -/
theorem sameInstance_of_classFailure {v : View Sig} (h : classFailure registry v = none)
    {x y : Nat × GLawfulProtocolRule Sig × TimeMetaId × Node Sig}
    (hx : x ∈ v.steps) (hy : y ∈ v.steps) (hr : x.1 = y.1) :
    x.2.1 = y.2.1 ∧ (sameInstance registry v x.2.1 x.2.2.2 y.2.2.2 = true ∨
      sameInstance registry v y.2.1 y.2.2.2 x.2.2.2 = true) := by
  by_cases hxy : x = y
  · subst hxy
    exact ⟨rfl, .inl (by simp [sameInstance, equated])⟩
  unfold classFailure at h
  simp only [Option.map_eq_none_iff] at h
  have hpairs := List.findSome?_eq_none_iff.mp h
  have key : ∀ p q : Nat × GLawfulProtocolRule Sig × TimeMetaId × Node Sig,
      (p, q) ∈ unorderedPairs v.steps → p.1 = q.1 →
        p.2.1 = q.2.1 ∧ sameInstance registry v p.2.1 p.2.2.2 q.2.2.2 = true := by
    rintro ⟨r₁, R₁, s₁, n₁⟩ ⟨r₂, R₂, s₂, n₂⟩ hp hpq
    have := hpairs _ hp
    simp only at hpq this
    subst hpq
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at this
    split at this
    · cases this
    · rename_i hR
      simp only [ne_eq, Decidable.not_not] at hR
      refine ⟨hR, ?_⟩
      split at this
      · assumption
      · cases this
  rcases mem_unorderedPairs_of_ne hx hy hxy with hp | hp
  · obtain ⟨hR, hs⟩ := key x y hp hr
    exact ⟨hR, .inl hs⟩
  · obtain ⟨hR, hs⟩ := key y x hp hr.symm
    exact ⟨hR.symm, .inr hs⟩

end View

/-! ## The instances of a leaf's certificate -/

section Instances

/-- **A leaf's certificate has no instance of its own**: its path adds explanations only, and
the instances are the leaf's nodes' (`Certificate.withNodes`). -/
theorem certificateOf_nodes {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {leaf : Ctx Sig} :
    ∀ {path : List (PathStep Sig)} {cert : Certificate Sig},
      certificateOf registry refs leaf path = .ok cert → cert.nodes = []
  | [], cert, h => by
      simp only [certificateOf, Except.ok.injEq] at h
      subst h
      rfl
  | st :: rest, cert, h => by
      simp only [certificateOf] at h
      split at h
      · rename_i c e hc _
        simp only [Except.ok.injEq] at h
        subst h
        show c.nodes = []
        exact certificateOf_nodes hc
      · rename_i c hc _
        simp only [Except.ok.injEq] at h
        subst h
        exact certificateOf_nodes hc
      all_goals cases h

/-- The instance of a rule's parameter in a certificate's instance of the rule, as
`paramPatterns` lists them. -/
theorem inst_of_paramPatterns {s : TimeMetaId} {lr : GLawfulProtocolRule Sig}
    {σ : TermMetaId → Sig.GTermPattern} {x : TermMetaId} (hx : x ∈ lr.rule.params) :
    (⟨s, lr, paramPatterns lr σ⟩ : Node Sig).inst x = σ x := by
  have hlt : x.val < metaCeil (lr.rule.params ++ lr.rule.metas) :=
    metaCeil_gt (List.mem_append_left _ hx)
  simp [Node.inst, paramPatterns, List.getD_eq_getElem?_getD, hlt]

/-- **The values a step takes from an instance**, at a parameter of its rule, are the instance's
there, evaluated. -/
theorem valuation_of_paramPatterns {i : Nat} {lr : GLawfulProtocolRule Sig}
    {σ : TermMetaId → Sig.GTermPattern} {tv : Sig.TermValuation} {x : TermMetaId}
    (hx : x ∈ lr.rule.params) :
    (⟨i, (paramPatterns lr σ).map (·.eval tv)⟩ : StepD Sig).valuation x = (σ x).eval tv := by
  have hlt : x.val < metaCeil (lr.rule.params ++ lr.rule.metas) :=
    metaCeil_gt (List.mem_append_left _ hx)
  simp [StepD.valuation, paramPatterns, List.getD_eq_getElem?_getD, hlt]

/-- **The instances of a leaf's certificate are its nodes'**, each the patterns of its rule's
parameters (`paramPatterns`). -/
theorem withNodes_node {cert : Certificate Sig} (hcert : cert.nodes = []) {X : Ctx Sig}
    {a : Node Sig} (ha : a ∈ (cert.withNodes X).nodes) :
    ∃ n, Constraint.node a.slot n ∈ X ∧ a = ⟨a.slot, n.rule, paramPatterns n.rule n.σ⟩ := by
  simp only [Certificate.withNodes, hcert, List.nil_append, List.mem_reverse,
    List.mem_filterMap] at ha
  obtain ⟨c, hc, hca⟩ := ha
  cases c <;> simp only [Option.some.injEq, reduceCtorEq] at hca
  subst hca
  exact ⟨_, hc, rfl⟩

/-- **A node of the leaf is an instance of its certificate.** -/
theorem mem_withNodes_of_node {cert : Certificate Sig} {X : Ctx Sig} {t : TimeMetaId}
    {n : Checker.Node Sig} (h : Constraint.node t n ∈ X) :
    (⟨t, n.rule, paramPatterns n.rule n.σ⟩ : Node Sig) ∈ (cert.withNodes X).nodes := by
  simp only [Certificate.withNodes, List.mem_append, List.mem_reverse, List.mem_filterMap]
  exact .inr ⟨_, h, rfl⟩

/-- The instance of a node of a context without destructors applies no destructor, at every
position. -/
theorem inst_constructorOnly_of_node {t : TimeMetaId} {n : Checker.Node Sig}
    (h : n.constructorOnly = true) (x : TermMetaId) :
    ((⟨t, n.rule, paramPatterns n.rule n.σ⟩ : Node Sig).inst x).constructorOnly = true := by
  simp only [Node.inst, paramPatterns, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hlt : x.val < metaCeil (n.rule.rule.params ++ n.rule.rule.metas)
  · simp only [List.getElem?_range hlt, Option.map_some, Option.getD_some]
    exact Node.σ_constructorOnly h _
  · rw [List.getElem?_eq_none (by simpa using hlt)]
    rfl

/-- A context with a node is read through the records of its constraints. -/
theorem readCtx_eq_flatMap {X : Ctx Sig} {t : TimeMetaId} {n : Checker.Node Sig}
    (h : Constraint.node t n ∈ X) : readCtx X = X.flatMap Constraint.expandOne := by
  have hany : X.any Constraint.isNode = true := List.any_eq_true.mpr ⟨_, h, rfl⟩
  simp only [readCtx, Ctx.expand, hany, ite_true]

/-- **A node of the leaf has its rule recorded at its slot**, in the leaf's expansion. -/
theorem ruleAt_mem_readCtx {X : Ctx Sig} {t : TimeMetaId} {n : Checker.Node Sig}
    (h : Constraint.node t n ∈ X) : Constraint.ruleAt n.rule t ∈ readCtx X := by
  rw [readCtx_eq_flatMap h]
  exact List.mem_flatMap.mpr ⟨_, h, by simp [Constraint.expandOne, Node.record]⟩

end Instances

/-- **On a leaf that passes the condition on classes and instances, the construction adds no
equation between the instances of one step** (`instanceEquations`): any two of one class with
one rule are `equated`, parameter by parameter.  So the construction reads the leaf as the check
does. -/
theorem instanceEquations_eq_nil {registry : GRuleRegistry Sig} {read : Ctx Sig}
    {cert : Certificate Sig} (h : classFailure registry (View.of registry read cert) = none) :
    instanceEquations registry read cert = [] := by
  unfold instanceEquations
  refine List.flatMap_eq_nil_iff.mpr fun p hni => ?_
  obtain ⟨n, i⟩ := p
  have hn : n ∈ cert.nodes := List.fst_mem_of_mem_zipIdx hni
  simp only
  split
  · rename_i first hfirst
    have hf : first ∈ cert.nodes := List.mem_of_mem_take (List.mem_of_find?_eq_some hfirst)
    have hp := List.find?_some hfirst
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hp
    obtain ⟨hR, hs⟩ := sameInstance_of_classFailure h
      (View.mem_steps_of_mem_nodes (registry := registry) (ctx := read) hf)
      (View.mem_steps_of_mem_nodes (registry := registry) (ctx := read) hn) hp.1
    simp only at hR hs
    refine List.filterMap_eq_nil_iff.mpr fun x hx => ?_
    have heq : equated registry (ctxDefs registry.theory read)
        ((ctxDefs registry.theory read).length + 1) (first.inst x) (n.inst x) = true := by
      rcases hs with hs | hs
      · simp only [sameInstance, List.all_eq_true] at hs
        exact hs x (hR ▸ hx)
      · simp only [sameInstance, List.all_eq_true] at hs
        exact equated_comm (hs x hx)
    simp [heq]
  · rfl

/-! ## Where a class is placed -/

section Placed

variable {registry : GRuleRegistry Sig}

/-- **A class with a step is placed where the step there stands for it.** -/
theorem Group.placedB_of_nodes {w : List (StepD Sig)} {g : Group Sig} {k : Nat}
    (hp : g.placedB registry w k = true) (hn : g.nodes ≠ []) :
    ∃ r' st', stepRuleAt? registry w k = some (r', st') ∧
      g.placedAtStep registry.theory r' st' = true := by
  replace hp := ((Bool.and_eq_true _ _).mp hp).1
  unfold Group.standsB Group.stateOnly at hp
  rw [List.isEmpty_eq_false_iff.mpr hn, Bool.false_and, Bool.false_and, Bool.false_or] at hp
  cases hst : stepRuleAt? registry w k with
  | none => rw [hst] at hp; cases hp
  | some p => rw [hst] at hp; exact ⟨p.1, p.2, rfl, hp⟩

/-- **A class without a step that observes an action or records a conclusion is placed where the
step there logs each such action and concludes each such conclusion.** -/
theorem Group.placedB_of_stepless {w : List (StepD Sig)} {g : Group Sig} {k : Nat}
    (hp : g.placedB registry w k = true) (hn : g.nodes = [])
    (hc : g.actions ≠ [] ∨ g.concluded ≠ []) :
    ∃ r' st', stepRuleAt? registry w k = some (r', st') ∧
      (∀ a ∈ g.actions, a.2 ∈ (stepView registry.theory r' st').label) ∧
      ∀ f ∈ g.concluded, f.2 ∈ (stepView registry.theory r' st').conclusions := by
  replace hp := ((Bool.and_eq_true _ _).mp hp).1
  unfold Group.standsB Group.stateOnly at hp
  have hs : (g.nodes.isEmpty && g.actions.isEmpty && g.concluded.isEmpty) = false := by
    rcases hc with hc | hc
    · simp [List.isEmpty_eq_false_iff.mpr hc]
    · simp [List.isEmpty_eq_false_iff.mpr hc]
  rw [hs, Bool.false_or] at hp
  cases hst : stepRuleAt? registry w k with
  | none => rw [hst] at hp; cases hp
  | some p =>
      rw [hst] at hp
      unfold Group.placedAtStep at hp
      rw [hn] at hp
      simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hp
      exact ⟨p.1, p.2, rfl, hp.1, hp.2⟩

/-- **A class without a step is placed where the state has the facts it places there.** -/
theorem Group.stateHasB_of_placedB {w : List (StepD Sig)} {g : Group Sig} {k : Nat}
    (hp : g.placedB registry w k = true) (hn : g.nodes = []) :
    ∀ f ∈ g.facts, stateHasB registry w k f.2 = true := by
  unfold Group.placedB at hp
  rw [hn] at hp
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    List.all_eq_true] at hp
  exact hp.2

/-- **A class with one step stands at a step of its rule**, with the step's values at the rule's
parameters, up to the normalizer; and it has that one step only. -/
theorem Group.placedAtStep_single {T : GTheory Sig} {g : Group Sig}
    {r' : GLawfulProtocolRule Sig} {st' : StepD Sig} (hp : g.placedAtStep T r' st' = true)
    {y : Nat × GLawfulProtocolRule Sig × StepD Sig} (hy : y ∈ g.nodes) :
    g.nodes = [y] ∧ r' = y.2.1 ∧
      ∀ x ∈ y.2.1.rule.params, T.normTerm (st'.valuation x) = T.normTerm (y.2.2.valuation x) := by
  unfold Group.placedAtStep at hp
  split at hp
  · rename_i slot r st hone
    rw [hone] at hy ⊢
    rcases List.mem_singleton.mp hy with rfl
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hp
    exact ⟨rfl, hp.1, hp.2⟩
  · rename_i hnil
    rw [hnil] at hy
    cases hy
  · cases hp

end Placed

/-- A test that fails where no element passes it passes at an element. -/
theorem exists_of_ite_any {α β : Type} {l : List α} {p : α → Bool} {o : β}
    (h : (if l.any p = true then none else some o) = none) : ∃ x ∈ l, p x = true := by
  split at h
  · exact List.any_eq_true.mp ‹_›
  · cases h

/-- The condition on the steps' instances at the constraint `hc` of the leaf's expansion, as
`x`, its match reduced. -/
local macro "instance_at " h:term:max hc:term:max " as " x:ident : tactic =>
  `(tactic| (have hI := ($h).noInstanceFailure
             unfold instanceFailure at hI
             simp only [Option.orElse_eq_or, Option.or_eq_none_iff] at hI
             have $x := List.findSome?_eq_none_iff.mp hI.1 _ $hc
             simp only at $x:ident))

/-! ## The realization of a solved leaf, class by class -/

section Realization

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig}

/-- **The solved check's view** of the leaf `X` with the certificate `cert`. -/
abbrev leafView (registry : GRuleRegistry Sig) (X : Ctx Sig) (cert : Certificate Sig) :
    View Sig :=
  View.of registry (readCtx X) (cert.withNodes X)

/-- **A leaf the solved check accepts, with the state the construction ends with on it**: the
certificate has no instance of its own (`certificateOf_nodes`), the construction assembled the
classes `gs` of the leaf as the check reads it (`readCtx`, without equations between the
instances of one step: `instanceEquations_eq_nil`) and keeps its invariant for them, the
carrier is structural, the leaf applies no destructor, and the leaf passes the conditions of the
check that the realization reads: equations and sorts, classes and instances, the steps'
instances, and observed actions. -/
structure SolvedBuilt (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (X : Ctx Sig)
    (cert : Certificate Sig) (gs : List (Group Sig)) (s : Built Sig) : Prop where
  nodes : cert.nodes = []
  groups : groups registry (readCtx X) (cert.withNodes X) (valuation registry (readCtx X)) =
    .ok gs
  sound : s.Sound registry D gs
  structural : registry.theory.constructorStructural = true
  noDestructor : NoDestructor X
  noEquationFailure : equationFailure registry (leafView registry X cert) (readCtx X) = none
  noClassFailure : classFailure registry (leafView registry X cert) = none
  noInstanceFailure :
    instanceFailure (leafView registry X cert) (readCtx X) (cert.withNodes X) = none
  noActionFailure : actionFailure registry (leafView registry X cert) (readCtx X) = none

variable {X : Ctx Sig} {cert : Certificate Sig} {gs : List (Group Sig)} {s : Built Sig}

/-- **The classes of a context's slots are those of its expansion**: a node's record, and the
ordering an edge or a chain adds, have no slot equality. -/
theorem slotClasses_readCtx (ctx : Ctx Sig) : slotClasses (readCtx ctx) = slotClasses ctx := by
  have hfix : ∀ {g : List (Nat × Nat) → Constraint Sig → List (Nat × Nat)} {l : Ctx Sig},
      (∀ b, ∀ a ∈ l, g b a = b) → ∀ b, l.foldl g b = b := by
    intro g l h b
    induction l generalizing b with
    | nil => rfl
    | cons a l ih =>
        rw [List.foldl_cons, h b a List.mem_cons_self]
        exact ih (fun b a ha => h b a (List.mem_cons_of_mem _ ha)) b
  simp only [readCtx, Ctx.expand]
  split
  · unfold slotClasses
    rw [List.foldl_flatMap]
    congr 1
    funext cls c
    cases c
    case node s n =>
      refine hfix (fun b d hd => ?_) cls
      simp only [Constraint.expandOne, Node.record, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_flatMap] at hd
      rcases hd with rfl | ⟨F, -, hF⟩ | ⟨_, -, rfl⟩
      · rfl
      · unfold Node.recordPremise at hF
        split at hF <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hF <;>
          rcases hF with rfl | rfl <;> rfl
      · rfl
    case edge s k t l =>
      refine hfix (fun b d hd => ?_) cls
      simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> rfl
    case chain s k t l =>
      refine hfix (fun b d hd => ?_) cls
      simp only [Constraint.expandOne, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> rfl
    all_goals simp [Constraint.expandOne]
  · rfl

namespace SolvedBuilt

variable (h : SolvedBuilt registry D X cert gs s)
include h

/-- Every step of the built trace is of a rule of the registry. -/
theorem rules : ∀ st ∈ s.steps.reverse, (registry.rules[st.rule]?).isSome = true :=
  fun st hst => h.sound.rules st (List.mem_reverse.mp hst)

/-- An instance of the certificate is a node of the leaf. -/
theorem node_of_mem {a : Node Sig} (ha : a ∈ (cert.withNodes X).nodes) :
    ∃ n, Constraint.node a.slot n ∈ X ∧ a = ⟨a.slot, n.rule, paramPatterns n.rule n.σ⟩ :=
  withNodes_node h.nodes ha

/-- The instance of a node of the certificate applies no destructor, at every position. -/
theorem inst_constructorOnly {a : Node Sig} (ha : a ∈ (cert.withNodes X).nodes) (x : TermMetaId) :
    (a.inst x).constructorOnly = true := by
  obtain ⟨n, hn, ha'⟩ := h.node_of_mem ha
  rw [ha']
  exact inst_constructorOnly_of_node (h.noDestructor _ hn) x

/-- **Two instances the check reads in one class have one rule, and parameters of one value**
under the construction's valuation (the condition on classes and instances). -/
theorem evalInst {e₁ e₂ : Nat × GLawfulProtocolRule Sig × TimeMetaId × Node Sig}
    (h₁ : e₁ ∈ (leafView registry X cert).steps) (h₂ : e₂ ∈ (leafView registry X cert).steps)
    (hr : e₁.1 = e₂.1) :
    e₁.2.1 = e₂.2.1 ∧ ∀ x ∈ e₁.2.1.rule.params,
      (e₁.2.2.2.inst x).eval (valuation registry (readCtx X)) =
        (e₂.2.2.2.inst x).eval (valuation registry (readCtx X)) := by
  obtain ⟨hR, hs⟩ := sameInstance_of_classFailure h.noClassFailure h₁ h₂ hr
  have hc₁ := h.inst_constructorOnly (View.mem_nodes_of_mem_steps h₁).1
  have hc₂ := h.inst_constructorOnly (View.mem_nodes_of_mem_steps h₂).1
  refine ⟨hR, fun x hx => ?_⟩
  rcases hs with hs | hs
  · simp only [sameInstance, List.all_eq_true] at hs
    exact eval_eq_of_equated h.structural h.noDestructor.expand (hc₁ x) (hc₂ x) (hs x hx)
  · simp only [sameInstance, List.all_eq_true] at hs
    exact (eval_eq_of_equated h.structural h.noDestructor.expand (hc₂ x) (hc₁ x)
      (hs x (hR ▸ hx))).symm

/-- **The step at the time point of a class with a step**: of the class's rule, with the values
of an instance `n₀` of the class at the rule's parameters, up to the normalizer. -/
theorem step {k : Nat} {R : GLawfulProtocolRule Sig} {t : TimeMetaId}
    (hp : (classRep (slotClasses X) t.val, k) ∈ s.points)
    (hR : Constraint.ruleAt R t ∈ readCtx X) :
    ∃ st n₀, stepRuleAt? registry s.steps.reverse k = some (R, st) ∧
      n₀ ∈ (cert.withNodes X).nodes ∧ n₀.rule = R ∧
      classRep (slotClasses (readCtx X)) n₀.slot.val =
        classRep (slotClasses (readCtx X)) t.val ∧
      ∀ x ∈ R.rule.params, registry.theory.normTerm (st.valuation x) =
        registry.theory.normTerm ((n₀.inst x).eval (valuation registry (readCtx X))) := by
  rw [← slotClasses_readCtx X] at hp
  obtain ⟨g, hg, hgrep, hpl⟩ := h.sound.placed _ hp
  obtain ⟨nodes, hm, rfl⟩ := groups_eq h.groups
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hg
  have hgn : (Group.of registry.theory (readCtx X) (slotClasses (readCtx X))
      (valuation registry (readCtx X)) nodes r).nodes =
        dedupSteps registry.theory
          (nodes.filter fun x => classRep (slotClasses (readCtx X)) x.1 == r) := rfl
  have hr : r = classRep (slotClasses (readCtx X)) t.val := hgrep
  subst hr
  -- the `ruleAt` is a step of the class
  have hRs : (R, t) ∈ ruledSlots (readCtx X) := List.mem_filterMap.mpr ⟨_, hR, rfl⟩
  obtain ⟨x, hx, hfx⟩ := (mapExcept_ok hm).1 _ hRs
  obtain ⟨n, i, -, -, rfl⟩ := ruledStep_eq hfx
  have hxm : (t.val, R, (⟨i, n.params.map (·.eval (valuation registry (readCtx X)))⟩ :
      StepD Sig)) ∈ nodes.filter fun x => classRep (slotClasses (readCtx X)) x.1 ==
        classRep (slotClasses (readCtx X)) t.val :=
    List.mem_filter.mpr ⟨hx, beq_self_eq_true _⟩
  obtain ⟨y, hy0, hyR, -⟩ := exists_mem_dedupSteps hxm
  have hy := hgn ▸ hy0
  -- so the class is placed at a step that stands for its one step
  obtain ⟨r', st', hst, hpa⟩ := Group.placedB_of_nodes hpl (List.ne_nil_of_mem hy)
  obtain ⟨-, hr', hagree⟩ := Group.placedAtStep_single hpa hy
  -- the kept step is the step of a `ruleAt` of the class, with `nodeAt`'s instance
  obtain ⟨hmn, hmc⟩ := List.mem_filter.mp (mem_of_mem_dedupSteps hy0)
  obtain ⟨⟨lr, s₀⟩, -, hfs₀⟩ := (mapExcept_ok hm).2 _ hmn
  obtain ⟨n₀, i₀, hn₀, -, heq⟩ := ruledStep_eq hfs₀
  subst heq
  simp only at hyR hr' hagree hmc
  subst hyR hr'
  obtain ⟨hn₀m, hn₀s, hn₀r⟩ := nodeAt_mem hn₀
  obtain ⟨m, -, hm₀⟩ := h.node_of_mem hn₀m
  have hrule : n₀.rule = m.rule := congrArg Node.rule hm₀
  have hpars : n₀.params = paramPatterns m.rule m.σ := congrArg Node.params hm₀
  refine ⟨st', n₀, hst, hn₀m, hn₀r, by rw [hn₀s]; simpa using hmc, fun x hx => ?_⟩
  have hx' : x ∈ m.rule.rule.params := by rw [← hrule, hn₀r]; exact hx
  rw [hagree x hx]
  have hinst : n₀.inst x = m.σ x := by
    unfold Node.inst
    rw [hpars]
    exact inst_of_paramPatterns (s := n₀.slot) hx'
  rw [hinst]
  simp only [hpars, valuation_of_paramPatterns hx']

/-- **The step at the time point of a slot where the check reads an instance**: of the instance's
rule, and its values agree with the instance's at the rule's parameters, up to the normalizer. -/
theorem stepOf {k : Nat} {t : TimeMetaId} (hp : (classRep (slotClasses X) t.val, k) ∈ s.points)
    {R : GLawfulProtocolRule Sig} {a : Node Sig}
    (hst : (R, a) ∈ (leafView registry X cert).stepsAt t) :
    ∃ st, stepRuleAt? registry s.steps.reverse k = some (R, st) ∧
      ∀ x ∈ R.rule.params, registry.theory.normTerm
        ((a.inst x).eval (valuation registry (readCtx X))) =
          registry.theory.normTerm (st.valuation x) := by
  simp only [View.stepsAt, List.mem_filterMap] at hst
  obtain ⟨⟨r, R', t', a'⟩, he, hee⟩ := hst
  simp only at hee
  split at hee
  · rename_i hrt
    simp only [Option.some.injEq, Prod.mk.injEq] at hee
    obtain ⟨h₁, h₂⟩ := hee
    rw [h₁, h₂] at he
    obtain ⟨ha, hR, -, hr⟩ := View.mem_nodes_of_mem_steps he
    simp only at ha hR hr
    obtain ⟨m, hmX, hm⟩ := h.node_of_mem ha
    have hmr : a.rule = m.rule := congrArg Node.rule hm
    have hRt : Constraint.ruleAt R a.slot ∈ readCtx X := by
      rw [hR, hmr]
      exact ruleAt_mem_readCtx hmX
    have hrt' : r = classRep (slotClasses (readCtx X)) t.val := by simpa [View.rep, View.of] using hrt
    have hp' : (classRep (slotClasses X) a.slot.val, k) ∈ s.points := by
      rw [← slotClasses_readCtx X, ← hr, hrt', slotClasses_readCtx X]
      exact hp
    obtain ⟨st, n₀, hst, hn₀, hn₀r, hn₀c, hagree⟩ := h.step hp' hRt
    have he₀ := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X) hn₀
    obtain ⟨-, hinst⟩ := h.evalInst he he₀ (by simp only; rw [hr, hn₀c])
    refine ⟨st, hst, fun x hx => ?_⟩
    simp only at hinst
    rw [hinst x hx, hagree x hx]
  · cases hee

omit h in
/-- **A pattern of a rule's fact, read through an instance the check finds equal to `F` after the
definitions**: under the construction's valuation, `F` is the rule's fact under the values of a
step that agrees with the instance at the rule's parameters, up to the normalizer. -/
theorem evalT_of_resFact {R : GLawfulProtocolRule Sig} {P F : GFactPattern Sig}
    (hP : ∀ x ∈ P.metas, x ∈ R.rule.params) {a : Node Sig} {ρ : Sig.TermValuation}
    (hagree : ∀ x ∈ R.rule.params, registry.theory.normTerm
      ((a.inst x).eval (valuation registry (readCtx X))) = registry.theory.normTerm (ρ x))
    (hF : (leafView registry X cert).resFact (P.subst a.inst) =
      (leafView registry X cert).resFact F) :
    F.evalT registry.theory (valuation registry (readCtx X)) = P.evalT registry.theory ρ := by
  rw [← evalT_eq_of_resFact hF]
  have := GFactPattern.evalT_congr_normal registry.theory P (ρ₁ := fun x =>
    (a.inst x).eval (valuation registry (readCtx X))) (ρ₂ := ρ)
    fun x hx => hagree x (hP x hx)
  unfold GFactPattern.evalT at this ⊢
  rw [GFactPattern.eval_subst]
  exact this

/-- **A premise the check reads at an instance of a slot's class is a premise of the step at its
time point.** -/
theorem premise {k : Nat} {t : TimeMetaId} (hp : (classRep (slotClasses X) t.val, k) ∈ s.points)
    {R : GLawfulProtocolRule Sig} {a : Node Sig}
    (hst : (R, a) ∈ (leafView registry X cert).stepsAt t) {F : GFactPattern Sig}
    (hF : ((leafView registry X cert).premises R a).contains
      ((leafView registry X cert).resFact F) = true) :
    ∃ st, stepRuleAt? registry s.steps.reverse k = some (R, st) ∧
      F.evalT registry.theory (valuation registry (readCtx X)) ∈
        premisesOf registry.theory R st.valuation := by
  obtain ⟨st, hst', hagree⟩ := h.stepOf hp hst
  obtain ⟨P, hP, hPF⟩ := List.mem_map.mp (List.contains_iff_mem.mp hF)
  refine ⟨st, hst', ?_⟩
  rw [evalT_of_resFact (fun x hx => Checker.Node.mem_params_of_premise (n := ⟨R, []⟩) hP x hx)
    hagree hPF]
  exact List.mem_map.mpr ⟨P, hP, rfl⟩

/-- **A conclusion the check reads at an instance of a slot's class is a conclusion of the step
at its time point.** -/
theorem conclusion {k : Nat} {t : TimeMetaId}
    (hp : (classRep (slotClasses X) t.val, k) ∈ s.points) {R : GLawfulProtocolRule Sig}
    {a : Node Sig} (hst : (R, a) ∈ (leafView registry X cert).stepsAt t)
    {F : GFactPattern Sig}
    (hF : ((leafView registry X cert).conclusions R a).contains
      ((leafView registry X cert).resFact F) = true) :
    ∃ st, stepRuleAt? registry s.steps.reverse k = some (R, st) ∧
      F.evalT registry.theory (valuation registry (readCtx X)) ∈
        conclusionsOf registry.theory R st.valuation := by
  obtain ⟨st, hst', hagree⟩ := h.stepOf hp hst
  obtain ⟨P, hP, hPF⟩ := List.mem_map.mp (List.contains_iff_mem.mp hF)
  refine ⟨st, hst', ?_⟩
  rw [evalT_of_resFact
    (fun x hx => Checker.Node.mem_params_of_conclusion (n := ⟨R, []⟩) hP x hx) hagree hPF]
  exact List.mem_map.mpr ⟨P, hP, rfl⟩

/-- **An action an instance of a slot's class logs, as the check reads it** (`logsAction`), is
logged by the step at the slot's time point. -/
theorem action {k : Nat} {t : TimeMetaId} (hp : (classRep (slotClasses X) t.val, k) ∈ s.points)
    {R : GLawfulProtocolRule Sig} {a : Node Sig}
    (hst : (R, a) ∈ (leafView registry X cert).stepsAt t) {A : GActionPattern Sig}
    (hA : A.constructorOnly = true)
    (hlog : logsAction registry (leafView registry X cert) R a A = true) :
    ∃ st, stepRuleAt? registry s.steps.reverse k = some (R, st) ∧
      A.evalT registry.theory (valuation registry (readCtx X)) ∈
        (stepView registry.theory R st).label := by
  obtain ⟨st, hst', hagree⟩ := h.stepOf hp hst
  refine ⟨st, hst', ?_⟩
  -- the instance's rule applies no destructor, and neither does its instance
  have ha : a ∈ (cert.withNodes X).nodes := by
    simp only [View.stepsAt, List.mem_filterMap] at hst
    obtain ⟨e, he, hee⟩ := hst
    split at hee
    · simp only [Option.some.injEq, Prod.mk.injEq] at hee
      obtain ⟨-, rfl⟩ := hee
      exact (View.mem_nodes_of_mem_steps he).1
    · cases hee
  have hRa : R = a.rule := by
    simp only [View.stepsAt, List.mem_filterMap] at hst
    obtain ⟨e, he, hee⟩ := hst
    split at hee
    · simp only [Option.some.injEq, Prod.mk.injEq] at hee
      obtain ⟨rfl, rfl⟩ := hee
      exact (View.mem_nodes_of_mem_steps he).2.1
    · cases hee
  obtain ⟨m, hmX, hm⟩ := h.node_of_mem ha
  have hmr : R = m.rule := hRa.trans (congrArg Node.rule hm)
  have hrc : ruleConstructorOnly R = true := by
    rw [hmr]; exact (Node.constructorOnly_iff.mp (h.noDestructor _ hmX)).1
  have hsub : SubstNoDestructor a.inst := fun x => h.inst_constructorOnly ha x
  simp only [logsAction, List.any_eq_true] at hlog
  obtain ⟨P, hP, hPA⟩ := hlog
  split at hPA
  · rename_i eqs heqs
    have hPc : (P.subst a.inst).constructorOnly = true :=
      GActionPattern.constructorOnly_subst hsub P ((ruleConstructorOnly_iff.mp hrc).2.1 P hP)
    have hc := actionArgEquations_noDestructor heqs hPc hA
    have hev : (P.subst a.inst).eval (valuation registry (readCtx X)) =
        A.eval (valuation registry (readCtx X)) :=
      eval_eq_of_actionArgEquations heqs fun e he =>
        eval_eq_of_equated h.structural h.noDestructor.expand (hc e he).1 (hc e he).2
          (List.all_eq_true.mp hPA e he)
    have hA' : A.evalT registry.theory (valuation registry (readCtx X)) =
        P.evalT registry.theory st.valuation := by
      unfold GActionPattern.evalT
      rw [← hev, GActionPattern.eval_subst]
      have := GActionPattern.evalT_congr_normal registry.theory P (ρ₁ := fun x =>
        (a.inst x).eval (valuation registry (readCtx X))) (ρ₂ := st.valuation)
        fun x hx => hagree x (Checker.Node.mem_params_of_action (n := ⟨R, []⟩) hP x hx)
      unfold GActionPattern.evalT at this
      exact this
    rw [hA']
    exact List.mem_map.mpr ⟨P, hP, rfl⟩
  · cases hPA

omit h in
/-- **A slot of a class with a node of the leaf has an instance the check reads.** -/
theorem stepAt_isSome {t : TimeMetaId}
    (hstep : ∃ t' n, Constraint.node t' n ∈ X ∧
      classRep (slotClasses X) t'.val = classRep (slotClasses X) t.val) :
    ((leafView registry X cert).stepAt t).isSome = true := by
  obtain ⟨t', n, hn, hrep⟩ := hstep
  have he := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
    (mem_withNodes_of_node (cert := cert) hn)
  unfold View.stepAt
  cases hf : (leafView registry X cert).steps.find?
      (fun x => x.1 == (leafView registry X cert).rep t) with
  | none =>
      refine absurd (List.find?_eq_none.mp hf _ he) ?_
      simp only [View.rep, View.of, beq_iff_eq, not_not]
      rw [slotClasses_readCtx]
      exact hrep
  | some _ => rfl

omit h in
/-- **The class of a slot without an instance the check reads has no step in the
construction.** -/
theorem group_nodes_nil {t : TimeMetaId} (hnone : (leafView registry X cert).stepAt t = none)
    {nodes : List (Nat × GLawfulProtocolRule Sig × StepD Sig)}
    (hm : mapExcept (ruledStep registry (cert.withNodes X) (valuation registry (readCtx X)))
      (ruledSlots (readCtx X)) = .ok nodes) :
    (Group.of registry.theory (readCtx X) (slotClasses (readCtx X))
      (valuation registry (readCtx X)) nodes
      (classRep (slotClasses (readCtx X)) t.val)).nodes = [] := by
  show dedupSteps _ _ = []
  rw [List.filter_eq_nil_iff.mpr fun x hx => ?_]
  · rfl
  obtain ⟨⟨lr, s'⟩, -, hfx⟩ := (mapExcept_ok hm).2 _ hx
  obtain ⟨n', i', hn', -, rfl⟩ := ruledStep_eq hfx
  obtain ⟨hn'm, hn's, -⟩ := nodeAt_mem hn'
  have he := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X) hn'm
  intro hrep
  unfold View.stepAt at hnone
  rw [Option.map_eq_none_iff] at hnone
  refine absurd (List.find?_eq_none.mp hnone _ he) ?_
  simp only [View.rep, View.of, beq_iff_eq, not_not]
  rw [hn's]
  simpa using hrep

/-- The class of the slot `t`, as the construction assembles it, placed at the time point `k`. -/
theorem group {k : Nat} {t : TimeMetaId} (hp : (classRep (slotClasses X) t.val, k) ∈ s.points) :
    ∃ nodes, mapExcept (ruledStep registry (cert.withNodes X) (valuation registry (readCtx X)))
        (ruledSlots (readCtx X)) = .ok nodes ∧
      (Group.of registry.theory (readCtx X) (slotClasses (readCtx X))
        (valuation registry (readCtx X)) nodes
        (classRep (slotClasses (readCtx X)) t.val)).placedB registry s.steps.reverse k = true := by
  rw [← slotClasses_readCtx X] at hp
  obtain ⟨g, hg, hgrep, hpl⟩ := h.sound.placed _ hp
  obtain ⟨nodes, hm, rfl⟩ := groups_eq h.groups
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hg
  have hr : r = classRep (slotClasses (readCtx X)) t.val := hgrep
  subst hr
  exact ⟨nodes, hm, hpl⟩

/-- **A node of the leaf is the step at its slot's time point**: its rule, with its instance's
values at the rule's parameters, up to the normalizer. -/
theorem holdsB_node {t : TimeMetaId} {n : Checker.Node Sig} (hc : Constraint.node t n ∈ X)
    {iv : TimeValuation} (hp : (classRep (slotClasses X) t.val, iv t) ∈ s.points)
    {tv : Sig.TermValuation}
    (htv : ∀ m ∈ n.metas, tv m = valuation registry (readCtx X) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.node t n).holdsB registry s.steps.reverse tv iv π = true := by
  have he := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
    (mem_withNodes_of_node (cert := cert) hc)
  have hst : (n.rule, (⟨t, n.rule, paramPatterns n.rule n.σ⟩ : Node Sig)) ∈
      (leafView registry X cert).stepsAt t :=
    List.mem_filterMap.mpr ⟨_, he, by simp [View.rep, View.of]⟩
  obtain ⟨st, hst', hagree⟩ := h.stepOf hp hst
  simp only [Constraint.holdsB]
  rw [stepB_eq h.rules hst']
  simp only [decide_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
  intro x hx
  rw [← hagree x hx, inst_of_paramPatterns hx,
    GTermPattern.eval_congr (n.σ x) fun m hm => htv m (Checker.Node.mem_metas_of_param hx hm)]

/-- **A premise the leaf records at a slot is a premise of the step at its time point.** -/
theorem holdsB_premiseAt {F : GFactPattern Sig} {t : TimeMetaId}
    (hc : Constraint.premiseAt F t ∈ X) {iv : TimeValuation}
    (hp : (classRep (slotClasses X) t.val, iv t) ∈ s.points) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ F.metas, tv m = valuation registry (readCtx X) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.premiseAt F t).holdsB registry s.steps.reverse tv iv π = true := by
  instance_at h (Ctx.mem_expand_of_mem hc rfl) as hx
  obtain ⟨⟨R, a⟩, hst, hF⟩ := exists_of_ite_any hx
  obtain ⟨st, hst', hmem⟩ := h.premise hp hst hF
  simp only [Constraint.holdsB]
  rw [stepB_eq h.rules hst', GFactPattern.evalT_congr registry.theory F htv]
  exact List.contains_iff_mem.mpr hmem

/-- **A fresh-name premise the leaf records at a slot is a premise of the step at its time
point.** -/
theorem holdsB_frPremise {u : Sig.GTermPattern} {t : TimeMetaId}
    (hc : Constraint.frPremise u t ∈ X) {iv : TimeValuation}
    (hp : (classRep (slotClasses X) t.val, iv t) ∈ s.points) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ u.metas, tv m = valuation registry (readCtx X) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.frPremise u t).holdsB registry s.steps.reverse tv iv π = true := by
  instance_at h (Ctx.mem_expand_of_mem hc rfl) as hx
  obtain ⟨⟨R, a⟩, hst, hF⟩ := exists_of_ite_any hx
  obtain ⟨st, hst', hmem⟩ := h.premise hp hst hF
  simp only [Constraint.holdsB]
  rw [stepB_eq h.rules hst', GFactPattern.evalT_congr registry.theory (.Fr u) htv]
  exact List.contains_iff_mem.mpr hmem

/-- **A fact the leaf places in the state at a slot of a class with a node is in the state at its
time point**: it is a premise of the step there (the condition on instances), which fires in the
state before it. -/
theorem holdsB_factInState {F : GFactPattern Sig} {t : TimeMetaId}
    (hc : Constraint.factInState F t ∈ X) {iv : TimeValuation}
    (hp : (classRep (slotClasses X) t.val, iv t) ∈ s.points)
    (hstep : ∃ t' n, Constraint.node t' n ∈ X ∧
      classRep (slotClasses X) t'.val = classRep (slotClasses X) t.val)
    {tv : Sig.TermValuation}
    (htv : ∀ m ∈ F.metas, tv m = valuation registry (readCtx X) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.factInState F t).holdsB registry s.steps.reverse tv iv π = true := by
  obtain ⟨⟨R₀, a₀⟩, hst₀⟩ := Option.isSome_iff_exists.mp (stepAt_isSome (registry := registry) (cert := cert) hstep)
  instance_at h (Ctx.mem_expand_of_mem hc rfl) as hx
  simp only [hst₀] at hx
  obtain ⟨⟨R, a⟩, hst, hF⟩ := exists_of_ite_any hx
  obtain ⟨st, hst', hmem⟩ := h.premise hp hst hF
  obtain ⟨S, hS, hin⟩ := premise_mem_stateAtD h.sound.replays hst' hmem
  simp only [Constraint.holdsB, hS]
  rw [GFactPattern.evalT_congr registry.theory F htv]
  exact hin

/-- **A slot of a class with no node of the leaf has no instance the check reads**: the check's
steps are the leaf's nodes (`SolvedBuilt.node_of_mem`). -/
theorem stepAt_none {t : TimeMetaId}
    (hnone : ∀ t' n, Constraint.node t' n ∈ X →
      classRep (slotClasses X) t'.val ≠ classRep (slotClasses X) t.val) :
    (leafView registry X cert).stepAt t = none := by
  unfold View.stepAt
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro e he hrep
  obtain ⟨ha, -, -, he1⟩ := View.mem_nodes_of_mem_steps he
  obtain ⟨n, hn, -⟩ := h.node_of_mem ha
  refine hnone _ n hn ?_
  simp only [View.rep, View.of, beq_iff_eq] at hrep
  rw [← slotClasses_readCtx X, ← he1, hrep]

/-- **A fact the leaf places in the state at a slot of a class without a node is in the state at
its time point**: the class has no step in the construction, and a time point places such a
class only where the state has its facts (`Group.placedB`). -/
theorem holdsB_factInState_stepless {F : GFactPattern Sig} {t : TimeMetaId}
    (hc : Constraint.factInState F t ∈ X) {iv : TimeValuation}
    (hp : (classRep (slotClasses X) t.val, iv t) ∈ s.points)
    (hnone : ∀ t' n, Constraint.node t' n ∈ X →
      classRep (slotClasses X) t'.val ≠ classRep (slotClasses X) t.val)
    {tv : Sig.TermValuation}
    (htv : ∀ m ∈ F.metas, tv m = valuation registry (readCtx X) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.factInState F t).holdsB registry s.steps.reverse tv iv π = true := by
  obtain ⟨nodes, hm, hpl⟩ := h.group hp
  have hnil := group_nodes_nil (registry := registry) (h.stepAt_none hnone) hm
  have hmem : (t.val, F.evalT registry.theory (valuation registry (readCtx X))) ∈
      (Group.of registry.theory (readCtx X) (slotClasses (readCtx X))
        (valuation registry (readCtx X)) nodes
        (classRep (slotClasses (readCtx X)) t.val)).facts :=
    List.mem_filterMap.mpr ⟨_, List.mem_reverse.mpr (Ctx.mem_expand_of_mem hc rfl), by simp⟩
  have hs := Group.stateHasB_of_placedB hpl hnil _ hmem
  unfold stateHasB at hs
  simp only [Constraint.holdsB]
  rw [GFactPattern.evalT_congr registry.theory F htv]
  exact ((Bool.and_eq_true _ _).mp hs).2

/-- **A conclusion the leaf records at a slot is a conclusion of the step at its time point**: of
an instance of the class, as the condition on instances reads it, or, for a class without a
step, of the step the class is placed at. -/
theorem holdsB_conclusionAt {F : GFactPattern Sig} {t : TimeMetaId}
    (hc : Constraint.conclusionAt F t ∈ X) {iv : TimeValuation}
    (hp : (classRep (slotClasses X) t.val, iv t) ∈ s.points) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ F.metas, tv m = valuation registry (readCtx X) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.conclusionAt F t).holdsB registry s.steps.reverse tv iv π = true := by
  have hcr : Constraint.conclusionAt F t ∈ readCtx X := Ctx.mem_expand_of_mem hc rfl
  cases hsa : (leafView registry X cert).stepAt t with
  | some p =>
      instance_at h hcr as hx
      simp only [hsa, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ite_false] at hx
      obtain ⟨⟨R, a⟩, hst, hF⟩ := exists_of_ite_any hx
      obtain ⟨st, hst', hmem⟩ := h.conclusion hp hst hF
      simp only [Constraint.holdsB]
      rw [stepB_eq h.rules hst', GFactPattern.evalT_congr registry.theory F htv]
      exact List.contains_iff_mem.mpr hmem
  | none =>
      -- a class without a step: the step it is placed at concludes what it records
      obtain ⟨nodes, hm, hpl⟩ := h.group hp
      have hconc : (t.val, F.evalT registry.theory (valuation registry (readCtx X))) ∈
          (Group.of registry.theory (readCtx X) (slotClasses (readCtx X))
            (valuation registry (readCtx X)) nodes
            (classRep (slotClasses (readCtx X)) t.val)).concluded :=
        List.mem_filterMap.mpr ⟨_, List.mem_reverse.mpr hcr, by simp⟩
      obtain ⟨r', st', hst', -, hcon⟩ := Group.placedB_of_stepless hpl
        (group_nodes_nil hsa hm) (.inr (List.ne_nil_of_mem hconc))
      simp only [Constraint.holdsB]
      rw [stepB_eq h.rules hst', GFactPattern.evalT_congr registry.theory F htv]
      exact List.contains_iff_mem.mpr (hcon _ hconc)

/-- **A sort condition of the leaf holds under the realization's values**, on a carrier whose
constructors are structural (the condition on equations and sorts). -/
theorem holdsB_termCondition {c : GTermCondition Sig.toGTermSignature}
    (hc : Constraint.termCondition c ∈ X) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ c.metas, tv m = valuation registry (readCtx X) m)
    (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.termCondition c).holdsB registry s.steps.reverse tv iv π = true := by
  have hE := h.noEquationFailure
  unfold equationFailure at hE
  rw [Option.map_eq_none_iff] at hE
  have := List.findSome?_eq_none_iff.mp hE _ (Ctx.mem_expand_of_mem hc rfl)
  have hsort : sortMet (leafView registry X cert) c = true := by
    cases hm : sortMet (leafView registry X cert) c
    · simp [hm] at this
    · rfl
  simp only [Constraint.holdsB]
  rw [condB_congr htv]
  exact condB_of_sortMet h.structural hsort

/-- **An action the leaf observes at a slot is logged by the step at its time point**: an
instance of the class logs it (the condition on observed actions), or, for a class without a
step, the step the class is placed at logs it. -/
theorem holdsB_action {A : GActionPattern Sig} {t : TimeMetaId}
    (hc : Constraint.formula (.atom true (.action A t)) ∈ X) {iv : TimeValuation}
    (hp : (classRep (slotClasses X) t.val, iv t) ∈ s.points) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ A.metas, tv m = valuation registry (readCtx X) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.formula (.atom true (.action A t))).holdsB registry s.steps.reverse tv iv π =
      true := by
  have hcr : Constraint.formula (.atom true (.action A t)) ∈ readCtx X :=
    Ctx.mem_expand_of_mem hc rfl
  -- the step that logs the action, with its label
  suffices hlog : ∃ R st, stepRuleAt? registry s.steps.reverse (iv t) = some (R, st) ∧
      A.evalT registry.theory (valuation registry (readCtx X)) ∈
        (stepView registry.theory R st).label by
    obtain ⟨R, st, hst, hmem⟩ := hlog
    have hL : (labelsD registry s.steps.reverse)[iv t]? =
        some (stepView registry.theory R st).label := by
      simp [labelsD, List.getElem?_map, getElem?_instances h.rules, hst, stepView]
    simp only [Constraint.holdsB, formulaB, adjacentSlots?, TraceEval.evalG, TraceEval.atomB,
      ite_true, hL]
    rw [GActionPattern.evalT_congr registry.theory A htv, List.contains_iff_mem.mpr hmem]
  cases hsa : (leafView registry X cert).stepAt t with
  | some p =>
      have hA := h.noActionFailure
      unfold actionFailure at hA
      rw [Option.map_eq_none_iff] at hA
      have := List.findSome?_eq_none_iff.mp hA _ hcr
      simp only [hsa] at this
      split at this
      · rename_i hany
        obtain ⟨⟨R, a⟩, hm, hlg⟩ := List.any_eq_true.mp hany
        obtain ⟨st, hst', hmem⟩ := h.action hp hm (h.noDestructor _ hc) hlg
        exact ⟨R, st, hst', hmem⟩
      · cases this
  | none =>
      -- a class without a step: the step it is placed at logs what it observes
      obtain ⟨nodes, hm, hpl⟩ := h.group hp
      have hact : (t.val, A.evalT registry.theory (valuation registry (readCtx X))) ∈
          (Group.of registry.theory (readCtx X) (slotClasses (readCtx X))
            (valuation registry (readCtx X)) nodes
            (classRep (slotClasses (readCtx X)) t.val)).actions :=
        List.mem_filterMap.mpr ⟨_, List.mem_reverse.mpr hcr, by simp⟩
      obtain ⟨r', st', hst', hlog, -⟩ := Group.placedB_of_stepless hpl
        (group_nodes_nil hsa hm) (.inl (List.ne_nil_of_mem hact))
      exact ⟨r', st', hst', hlog _ hact⟩

/-- **The step at the time point of a node's slot is the node's rule**, with values that agree
with the node's instance at the rule's parameters, up to the normalizer. -/
theorem stepOfNode {k : Nat} {t : TimeMetaId} {n : Checker.Node Sig}
    (hc : Constraint.node t n ∈ X) (hp : (classRep (slotClasses X) t.val, k) ∈ s.points) :
    ∃ st, stepRuleAt? registry s.steps.reverse k = some (n.rule, st) ∧
      ∀ x ∈ n.rule.rule.params, registry.theory.normTerm (st.valuation x) =
        registry.theory.normTerm ((n.σ x).eval (valuation registry (readCtx X))) := by
  have he := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
    (mem_withNodes_of_node (cert := cert) hc)
  have hst : (n.rule, (⟨t, n.rule, paramPatterns n.rule n.σ⟩ : Node Sig)) ∈
      (leafView registry X cert).stepsAt t :=
    List.mem_filterMap.mpr ⟨_, he, by simp [View.rep, View.of]⟩
  obtain ⟨st, hst', hagree⟩ := h.stepOf hp hst
  exact ⟨st, hst', fun x hx => by rw [← hagree x hx, inst_of_paramPatterns hx]⟩

omit h in
/-- A fact pattern of a rule, under the values of a step that agrees with a node's instance, is
the node's fact under the construction's valuation. -/
theorem evalT_of_node {n : Checker.Node Sig} {P : GFactPattern Sig}
    (hP : ∀ x ∈ P.metas, x ∈ n.rule.rule.params) {ρ : Sig.TermValuation}
    (hagree : ∀ x ∈ n.rule.rule.params, registry.theory.normTerm (ρ x) =
      registry.theory.normTerm ((n.σ x).eval (valuation registry (readCtx X)))) :
    P.evalT registry.theory ρ =
      (P.subst n.σ).evalT registry.theory (valuation registry (readCtx X)) := by
  rw [GFactPattern.evalT_congr_normal registry.theory P fun x hx => hagree x (hP x hx)]
  unfold GFactPattern.evalT
  rw [GFactPattern.eval_subst]

/-- **An edge of the leaf joins two facts of one value on the built trace**: conclusion `k` of
the step at its source's time point is premise `l` of the step at its target's.  The two facts
have one value after the leaf's definitions (`edgesJoin_of_edgesUnified`, from the invariant of
reached contexts), and the steps there are the nodes' (`stepOfNode`). -/
theorem edge_facts {s₁ t₁ : TimeMetaId} {k l : Nat} (hu : EdgesUnified X)
    (he : Constraint.edge s₁ k t₁ l ∈ X) {i j : Nat}
    (hi : (classRep (slotClasses X) s₁.val, i) ∈ s.points)
    (hj : (classRep (slotClasses X) t₁.val, j) ∈ s.points) :
    (stepB registry s.steps.reverse i fun r ρ => stepB registry s.steps.reverse j fun r' ρ' =>
      match (conclusionsOf registry.theory r ρ)[k]?, (premisesOf registry.theory r' ρ')[l]? with
      | some f, some g => decide (f = g)
      | _, _ => false) = true := by
  obtain ⟨n, n', F, G, hn, hn', hF, hG, hFG⟩ :=
    edgesJoin_of_edgesUnified (cert := cert.withNodes X) h.structural h.noDestructor
      h.noEquationFailure hu s₁ k t₁ l he
  obtain ⟨st, hst, hag⟩ := h.stepOfNode hn hi
  obtain ⟨st', hst', hag'⟩ := h.stepOfNode hn' hj
  rw [stepB_eq h.rules hst, stepB_eq h.rules hst']
  obtain ⟨C, hC, rfl⟩ := Option.map_eq_some_iff.mp hF
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.mp hG
  have hCk : (conclusionsOf registry.theory n.rule st.valuation)[k]? =
      some ((C.subst n.σ).evalT registry.theory (valuation registry (readCtx X))) := by
    simp only [conclusionsOf, List.getElem?_map, hC, Option.map_some]
    rw [evalT_of_node (fun x hx =>
      Checker.Node.mem_params_of_conclusion (List.mem_of_getElem? hC) x hx) hag]
  have hPl : (premisesOf registry.theory n'.rule st'.valuation)[l]? =
      some ((P.subst n'.σ).evalT registry.theory (valuation registry (readCtx X))) := by
    simp only [premisesOf, List.getElem?_map, hP, Option.map_some]
    rw [evalT_of_node (fun x hx =>
      Checker.Node.mem_params_of_premise (List.mem_of_getElem? hP) x hx) hag']
  rw [hCk, hPl]
  simp only [decide_eq_true_eq]
  unfold GFactPattern.evalT
  rw [fact_eval_valuation, fact_eval_valuation]
  exact congrArg registry.theory.normFact (hFG (openNames registry (readCtx X)))

end SolvedBuilt

end Realization

/-! ## The realization the construction records -/

section Recorded

variable {registry : GRuleRegistry Sig}

/-- **The realization's value of a metavariable of the context** is the valuation's. -/
theorem Built.realization_tv (s : Built Sig) (ctx : Ctx Sig) (tv : Sig.TermValuation)
    {m : TermMetaId} (hm : m ∈ ctx.flatMap Constraint.termMetas) :
    (s.realization registry ctx tv).tv m = tv m := by
  have hmem : (m, tv m) ∈ (ctx.flatMap Constraint.termMetas).eraseDups.map fun m => (m, tv m) :=
    List.mem_map.mpr ⟨m, List.mem_eraseDups.mpr hm, rfl⟩
  show (match ((ctx.flatMap Constraint.termMetas).eraseDups.map fun m => (m, tv m)).find?
      (·.1 == m) with
    | some p => p.2
    | none => .const "") = tv m
  cases hf : ((ctx.flatMap Constraint.termMetas).eraseDups.map fun m => (m, tv m)).find?
      (·.1 == m) with
  | none => exact absurd (List.find?_eq_none.mp hf _ hmem) (by simp)
  | some p =>
      obtain ⟨m', -, rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hf)
      have : m' = m := by simpa using List.find?_some hf
      subst this
      rfl

/-- **The realization's time point of a slot it has one for** is the point the construction
recorded for the slot's class. -/
theorem Built.realization_iv (s : Built Sig) (ctx : Ctx Sig) (tv : Sig.TermValuation)
    {t : TimeMetaId} (ht : t ∈ (s.realization registry ctx tv).times.map Prod.fst) :
    (classRep (slotClasses ctx) t.val, (s.realization registry ctx tv).iv t) ∈ s.points := by
  -- every time point the realization lists for `t` is the point of its class
  have key : ∀ q ∈ (s.realization registry ctx tv).times, q.1 = t →
      ∃ p, s.points.find? (·.1 == classRep (slotClasses ctx) t.val) = some p ∧ q = (t, p.2) := by
    intro q hq hqt
    obtain ⟨t', -, hq⟩ := List.mem_filterMap.mp hq
    cases hf : s.points.find? (·.1 == classRep (slotClasses ctx) t'.val) with
    | none => rw [hf] at hq; cases hq
    | some p =>
        rw [hf] at hq
        simp only [Option.map_some, Option.some.injEq] at hq
        subst hq
        simp only at hqt
        subst hqt
        exact ⟨p, hf, rfl⟩
  obtain ⟨q, hq, hqt⟩ := List.mem_map.mp ht
  obtain ⟨p, hp, -⟩ := key q hq hqt
  have hiv : (s.realization registry ctx tv).iv t = p.2 := by
    unfold Realization.iv
    cases hf : (s.realization registry ctx tv).times.find? (·.1 == t) with
    | none => exact absurd (List.find?_eq_none.mp hf q hq) (by simp [hqt])
    | some q' =>
        obtain ⟨p', hp', rfl⟩ := key q' (List.mem_of_find?_eq_some hf)
          (by simpa using List.find?_some hf)
        rw [hp] at hp'
        cases hp'
        rfl
  rw [hiv]
  have hp1 : p.1 = classRep (slotClasses ctx) t.val := by simpa using List.find?_some hp
  rw [← hp1]
  exact List.mem_of_find?_eq_some hp

/-- **The realization has a time point for every slot of the context whose class has one**: the
construction lists each slot with its class's point. -/
theorem Built.mem_realization_times (s : Built Sig) (ctx : Ctx Sig) (tv : Sig.TermValuation)
    {t : TimeMetaId} (ht : t ∈ ctx.flatMap Constraint.timeMetas)
    (hp : s.points.any (·.1 == classRep (slotClasses ctx) t.val) = true) :
    t ∈ (s.realization registry ctx tv).times.map Prod.fst := by
  cases hf : s.points.find? (·.1 == classRep (slotClasses ctx) t.val) with
  | none =>
      obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp hp
      exact absurd (List.find?_eq_none.mp hf p hp) (by simpa using hpe)
  | some p =>
      exact List.mem_map.mpr ⟨(t, p.2), List.mem_filterMap.mpr
        ⟨t, List.mem_eraseDups.mpr ht, by rw [hf]; rfl⟩, rfl⟩

end Recorded

end Tamalean.Core.Refutation.SolvedForm
