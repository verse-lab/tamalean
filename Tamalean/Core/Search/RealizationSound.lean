import Tamalean.Core.Search.SolvedFormSound
import Tamalean.Core.Search.Resolution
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
slots, with the same instances.  This file proves what the two give together: at a slot whose
class is placed, the trace realizes the leaf's constraints there, under the construction's
valuation (`Constraint.holdsB`).

* **A built trace, position by position** (`getElem?_instances`, `stepB_eq`): every step of a
  built trace is of a rule of the registry, so the trace's rule instances are its steps; and a
  step of a trace that replays fires in the state before it, which holds its premises
  (`premise_mem_stateAtD`).
* **Evaluation reads a pattern after the definitions** (`eval_valuation`, `eval_eq_of_res`,
  `evalT_eq_of_resFact`): the valuation of a leaf is that of what its definitions resolve each
  metavariable to, so two patterns the check finds equal after the definitions have one value,
  and two it finds `equated` (modulo the theory, where the carrier compares open terms) one
  normal form (`normEval_of_equated`, from `openEq_sound`).
  And a sort condition the check finds met holds (`condB_of_sortMet`), on a carrier whose
  constructors are structural, where normalization fixes names.
* **The instances of one class**: the classes the construction assembles (`groups`) give every
  `ruleAt` the instance `nodeAt` finds, and the check's view (`View.instances`) gives the oldest
  `ruleAt` of a rule at a slot that same instance (`View.mem_instances_nodeAt`) and every node of
  the certificate to some `ruleAt` of it (`View.mem_instances_of_mem_nodes`, as the leaf's
  expansion has a `ruleAt` for each of its nodes).  The check's condition on classes relates any
  two of them, as the search equates two nodes (`sameInstance_of_classFailure`); the class's
  group, placed, has one step, whose values have every instance's normal forms (`stepAt`), so
  what any instance of the class records holds there.
* **The constraints at a placed class** (`SolvedBuilt`, the facts a solved leaf and its built
  trace give): its rules, nodes, premises and conclusions are the step's at its time point
  (`SolvedBuilt.holdsB_ruleAt`, `holdsB_node`, `holdsB_premiseAt`, `holdsB_frPremise`,
  `holdsB_conclusionAt`), the step there logs the actions it observes (`holdsB_action`), its facts in the state at a class with a step are in the state there
  (`holdsB_factInState`), its sort conditions hold (`holdsB_termCondition`), and it has no chain
  between two terms (`kdChain_not_mem`).  The realization the construction records reads its
  values and its time points off the state (`Built.realization_tv`, `Built.realization_iv`).
-/

namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- `equated` is symmetric. -/
theorem equated_comm {registry : GRuleRegistry Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {k : Nat} (a b : Sig.GTermPattern) :
    equated registry defs k a b = equated registry defs k b a := by
  unfold equated openEq
  dsimp only
  rw [Nat.max_comm (resolveN defs k a).freshCeil]
  congr 1
  · exact Bool.eq_iff_iff.mpr ⟨fun h => beq_iff_eq.mpr (beq_iff_eq.mp h).symm,
      fun h => beq_iff_eq.mpr (beq_iff_eq.mp h).symm⟩
  · exact congrArg _ (decide_eq_decide.mpr ⟨Eq.symm, Eq.symm⟩)

/-- A pattern is equated with itself. -/
theorem equated_self {registry : GRuleRegistry Sig} {defs : List (TermMetaId × Sig.GTermPattern)}
    {k : Nat} (a : Sig.GTermPattern) : equated registry defs k a a = true := by
  simp [equated]

end Tamalean.Core.Refutation.Search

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
    ∃ S, stateAtD registry w k = some S ∧ (S.linear.contains f || S.persistent.contains f) = true := by
  obtain ⟨S, S', hS, hfire⟩ := fires_of_replayFromD w ⟨[], []⟩ k (by simp [replayD] at hrep; simp [hrep]) h
  refine ⟨S, ?_, premise_mem_of_fireD hfire hf⟩
  unfold stateAtD
  rw [Nat.min_eq_left (Nat.le_of_lt (lt_length_of_stepRuleAt? h))]
  exact hS

end Trace

/-! ## Evaluation reads a pattern after the definitions -/

/-- **Resolution is the substitution of the definitions, applied as often as its fuel**: it stops
early only where the substitution changes nothing. -/
theorem resolveN_eq_substIter_self (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (p : Sig.GTermPattern) : resolveN defs n p = substIter (defsSubst defs) n p := by
  obtain ⟨j, hj, he, hf⟩ := resolveN_eq_substIter defs n p
  rcases Nat.lt_or_eq_of_le hj with hj | rfl
  · rw [he, substIter_of_fixed (hf hj) n hj.le]
  · exact he

/-- Evaluating a pattern substituted `n` times is evaluating it under the substitutes of its
metavariables. -/
theorem eval_substIter (σ : TermMetaId → Sig.GTermPattern) :
    ∀ (n : Nat) (p : Sig.GTermPattern) (θ : Sig.TermValuation),
      (substIter σ n p).eval θ = p.eval fun m => (substIter σ n (.metaVar m)).eval θ
  | 0, p, θ => by simp [substIter]
  | n + 1, p, θ => by
      show (substIter σ n (p.subst σ)).eval θ =
        p.eval fun m => (substIter σ n ((GTermPattern.metaVar m).subst σ)).eval θ
      rw [eval_substIter σ n (p.subst σ) θ, GTermPattern.eval_subst]
      congr 1
      funext m
      rw [GTermPattern.subst_metaVar, eval_substIter σ n (σ m) θ]

/-- **Evaluating what the definitions resolve a pattern to** is evaluating the pattern under
what they resolve its metavariables to. -/
theorem eval_resolveN (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat)
    (p : Sig.GTermPattern) (θ : Sig.TermValuation) :
    (resolveN defs n p).eval θ = p.eval fun m => (resolveN defs n (.metaVar m)).eval θ := by
  simp only [resolveN_eq_substIter_self]
  exact eval_substIter _ n p θ

section Valuation

variable (registry : GRuleRegistry Sig) (ctx : Ctx Sig)

/-- The valuation of a leaf is what its definitions resolve each metavariable to, under the
names of the variables they leave open. -/
theorem valuation_apply (m : TermMetaId) :
    valuation registry ctx m =
      (resolveN (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1)
        (.metaVar m)).eval (openNames registry ctx) := rfl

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
      (resolveFact (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) F).eval
        (openNames registry ctx) := by
  rw [resolveFact, GFactPattern.eval_subst]
  rfl

/-- **An action pattern under the valuation of a leaf** is the action the definitions resolve it
to (`resolveAct`), under the names of the open variables. -/
theorem act_eval_valuation (A : GActionPattern Sig) :
    A.eval (valuation registry ctx) =
      (resolveAct (ctxDefs registry.theory ctx) ((ctxDefs registry.theory ctx).length + 1) A).eval
        (openNames registry ctx) := by
  cases A <;> simp [resolveAct, GActionPattern.eval, eval_valuation]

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

/-- **Two actions the solved check finds equal after the definitions have one value** under the
construction's valuation. -/
theorem act_evalT_eq_of_resAct {registry : GRuleRegistry Sig} {read : Ctx Sig}
    {cert : Certificate Sig} {A B : GActionPattern Sig}
    (h : (View.of registry read cert).resAct A = (View.of registry read cert).resAct B) :
    A.evalT registry.theory (valuation registry read) =
      B.evalT registry.theory (valuation registry read) := by
  unfold GActionPattern.evalT
  rw [act_eval_valuation, act_eval_valuation]
  exact congrArg (fun A => registry.theory.normAction (A.eval (openNames registry read))) h

/-- **Two patterns the solved check finds equated after the definitions have one normal form**
under the construction's valuation: one value, or, where the carrier compares open terms, values
equal modulo the theory (`openEq_sound`, under the open-comparison law). -/
theorem normEval_of_equated {registry : GRuleRegistry Sig} {read : Ctx Sig}
    {p q : Sig.GTermPattern}
    (h : equated registry (ctxDefs registry.theory read)
      ((ctxDefs registry.theory read).length + 1) p q = true) :
    registry.theory.normTerm (p.eval (valuation registry read)) =
      registry.theory.normTerm (q.eval (valuation registry read)) := by
  rw [eval_valuation, eval_valuation]
  simp only [equated, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at h
  rcases h with h | ⟨hs, ho⟩
  · rw [h]
  · exact openEq_sound registry.theory hs ho _

/-- **An action whose arguments have the normal forms of another's** has its normal form. -/
theorem GActionPattern.evalT_eq_of_argEquations (T : GTheory Sig) {A B : GActionPattern Sig}
    {eqs : List (Sig.GTermPattern × Sig.GTermPattern)} {tv : Sig.TermValuation}
    (h : actionArgEquations A B = some eqs)
    (heq : ∀ e ∈ eqs, T.normTerm (e.1.eval tv) = T.normTerm (e.2.eval tv)) :
    A.evalT T tv = B.evalT T tv := by
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A <;> cases B <;> simp only [actionArgEquations, reduceCtorEq] at h
  case ProtoAction.ProtoAction x as y bs =>
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨rfl, hlen⟩ := hc
      cases h
      simp only [GActionPattern.eval, GAction.mapTerms, List.map_map]
      congr 1
      induction as generalizing bs with
      | nil => cases bs <;> simp_all
      | cons a as ih =>
          cases bs with
          | nil => simp at hlen
          | cons b bs =>
              simp only [List.map_cons, List.cons.injEq, Function.comp_apply]
              exact ⟨heq (a, b) (by simp), ih bs (by simpa using hlen)
                fun e he => heq e (by simp [he])⟩
    · cases h
  all_goals
    cases h
    have h₁ := heq _ (List.mem_singleton_self _)
    simp only at h₁
    simp only [GActionPattern.eval, GAction.mapTerms, h₁]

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
    ∃ nodes, mapExcept (ruledStep registry ctx cert tv) (ruledSlots ctx) = .ok nodes ∧
      gs = (classReps ctx (slotClasses ctx)).map
        (Group.of registry.theory ctx (slotClasses ctx) tv nodes) := by
  unfold groups at h
  cases hm : mapExcept (ruledStep registry ctx cert tv) (ruledSlots ctx) with
  | error e => simp [hm, Except.map] at h
  | ok nodes =>
      simp only [hm, Except.map, Except.ok.injEq] at h
      exact ⟨nodes, rfl, h.symm⟩

/-- **The step of a `ruleAt`**: its rule, at its index in the registry, with the values of the
instance `nodeAt` finds. -/
theorem ruledStep_eq {ctx : Ctx Sig} {cert : Certificate Sig} {tv : Sig.TermValuation}
    {lr : GLawfulProtocolRule Sig} {s : TimeMetaId} {x : Nat × GLawfulProtocolRule Sig × StepD Sig}
    (h : ruledStep registry ctx cert tv (lr, s) = .ok x) :
    ∃ n i, nodeAt ctx cert lr s = some n ∧ registry.rules[i]? = some lr ∧
      x = (s.val, lr, ⟨i, n.params.map (·.eval tv)⟩) := by
  simp only [ruledStep] at h
  cases hn : nodeAt ctx cert lr s with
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

/-- One step of the fold of `View.instances`: the `ruleAt` of `p.1` at `p.2` gets the instance
the certificate records there, by the number of `ruleAt`s of the rule at the slot before it, or
the one `nodeAt` finds. -/
def instStep (ctx : Ctx Sig) (cert : Certificate Sig)
    (acc : List (GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig)))
    (p : GLawfulProtocolRule Sig × TimeMetaId) :
    List (GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig)) :=
  acc ++ [(p.1, p.2, (cert.nodes.filter fun n => n.slot == p.2 && decide (n.rule = p.1))[
    acc.countP (fun e => e.2.1 == p.2 && decide (e.1 = p.1))]?.orElse
      fun _ => nodeAt ctx cert p.1 p.2)]

theorem View.instances_eq (ctx : Ctx Sig) (cert : Certificate Sig) :
    View.instances ctx cert = ((ruledSlots ctx).reverse.foldl (instStep ctx cert) []).reverse :=
  rfl

theorem mem_foldl_instStep_of_mem (ctx : Ctx Sig) (cert : Certificate Sig) :
    ∀ (L : List (GLawfulProtocolRule Sig × TimeMetaId))
      (acc : List (GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig))) e,
      e ∈ acc → e ∈ L.foldl (instStep ctx cert) acc
  | [], _, _, h => h
  | _ :: L, _, e, h => mem_foldl_instStep_of_mem ctx cert L _ e (List.mem_append_left _ h)

/-- **The `j`-th `ruleAt` of `lr` at `s` gets the `j`-th instance the certificate records
there**, or `nodeAt`'s where it records none. -/
theorem mem_foldl_instStep (ctx : Ctx Sig) (cert : Certificate Sig)
    (lr : GLawfulProtocolRule Sig) (s : TimeMetaId) (j : Nat) :
    ∀ (L : List (GLawfulProtocolRule Sig × TimeMetaId))
      (acc : List (GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig))),
      acc.countP (fun e => e.2.1 == s && decide (e.1 = lr)) ≤ j →
      j < acc.countP (fun e => e.2.1 == s && decide (e.1 = lr)) + L.count (lr, s) →
      (lr, s, (cert.nodes.filter fun n => n.slot == s && decide (n.rule = lr))[j]?.orElse
        fun _ => nodeAt ctx cert lr s) ∈ L.foldl (instStep ctx cert) acc
  | [], acc, h₁, h₂ => by simp at h₂; omega
  | a :: L, acc, h₁, h₂ => by
      rw [List.foldl_cons]
      by_cases ha : a = (lr, s)
      · subst ha
        rcases Nat.lt_or_eq_of_le h₁ with h₁ | h₁
        · refine mem_foldl_instStep ctx cert lr s j L _ ?_ ?_
          · simp only [instStep, List.countP_append, List.countP_singleton, beq_self_eq_true,
              decide_true, Bool.and_self, ite_true]
            omega
          · simp only [instStep, List.countP_append, List.countP_singleton, beq_self_eq_true,
              decide_true, Bool.and_self, ite_true]
            simp only [List.count_cons, beq_self_eq_true, ite_true] at h₂
            omega
        · refine mem_foldl_instStep_of_mem ctx cert L _ _ ?_
          simp only [instStep, ← h₁]
          exact List.mem_append_right _ (List.mem_singleton_self _)
      · have hk : (a.2 == s && decide (a.1 = lr)) = false := by
          cases hb : (a.2 == s && decide (a.1 = lr))
          · rfl
          · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hb
            exact absurd (Prod.ext hb.2 hb.1) ha
        have hc : (a :: L).count (lr, s) = L.count (lr, s) := by
          simp only [List.count_cons]
          split
          · rename_i h
            exact absurd (beq_iff_eq.mp h) ha
          · rfl
        rw [hc] at h₂
        refine mem_foldl_instStep ctx cert lr s j L _ ?_ ?_
        · simp only [instStep, List.countP_append, List.countP_singleton, hk,
            Bool.false_eq_true, ite_false, Nat.add_zero]
          omega
        · simp only [instStep, List.countP_append, List.countP_singleton, hk,
            Bool.false_eq_true, ite_false, Nat.add_zero]
          omega

/-- An instance the fold records is for a `ruleAt` it read. -/
theorem mem_foldl_instStep_cases (ctx : Ctx Sig) (cert : Certificate Sig) :
    ∀ (L : List (GLawfulProtocolRule Sig × TimeMetaId))
      (acc : List (GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig))) e,
      e ∈ L.foldl (instStep ctx cert) acc → e ∈ acc ∨ (e.1, e.2.1) ∈ L
  | [], _, _, h => .inl h
  | a :: L, acc, e, h => by
      rw [List.foldl_cons] at h
      rcases mem_foldl_instStep_cases ctx cert L _ e h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact .inl h
        · rw [List.mem_singleton.mp h]
          exact .inr List.mem_cons_self
      · exact .inr (List.mem_cons_of_mem _ h)

/-- **The oldest `ruleAt` of a rule at a slot gets the instance `nodeAt` finds**: the first the
certificate records there, else the one the actions observed there give. -/
theorem View.mem_instances_nodeAt {ctx : Ctx Sig} {cert : Certificate Sig}
    {lr : GLawfulProtocolRule Sig} {s : TimeMetaId} (h : (lr, s) ∈ ruledSlots ctx) :
    (lr, s, nodeAt ctx cert lr s) ∈ View.instances ctx cert := by
  have hm := mem_foldl_instStep ctx cert lr s 0 (ruledSlots ctx).reverse [] (Nat.zero_le _)
    (by simpa using List.count_pos_iff.mpr (List.mem_reverse.mpr h))
  have hfirst : (cert.nodes.filter fun n => n.slot == s && decide (n.rule = lr))[0]?.orElse
      (fun _ => nodeAt ctx cert lr s) = nodeAt ctx cert lr s := by
    rw [← List.head?_eq_getElem?, List.head?_filter]
    unfold nodeAt
    cases (cert.nodes.find? fun n => n.slot == s && decide (n.rule = lr)) <;> rfl
  rw [hfirst] at hm
  rw [View.instances_eq]
  exact List.mem_reverse.mpr hm

/-- **Every instance the certificate records is a `ruleAt`'s**, where the context has as many
`ruleAt`s of its rule at its slot as the certificate has instances there. -/
theorem View.mem_instances_of_mem_nodes {ctx : Ctx Sig} {cert : Certificate Sig} {n : Node Sig}
    (hn : n ∈ cert.nodes)
    (hc : (cert.nodes.filter fun m => m.slot == n.slot && decide (m.rule = n.rule)).length ≤
      (ruledSlots ctx).count (n.rule, n.slot)) :
    (n.rule, n.slot, some n) ∈ View.instances ctx cert := by
  have hr : n ∈ cert.nodes.filter fun m => m.slot == n.slot && decide (m.rule = n.rule) :=
    List.mem_filter.mpr ⟨hn, by simp⟩
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hr
  have hjl : j < (cert.nodes.filter fun m => m.slot == n.slot && decide (m.rule = n.rule)).length :=
    (List.getElem?_eq_some_iff.mp hj).1
  have hm := mem_foldl_instStep ctx cert n.rule n.slot j (ruledSlots ctx).reverse []
    (Nat.zero_le _) (by simp only [List.countP_nil, List.count_reverse]; omega)
  rw [hj] at hm
  rw [View.instances_eq]
  exact List.mem_reverse.mpr hm

/-- An instance the check reads is for a `ruleAt` of the context. -/
theorem View.mem_ruledSlots_of_mem_instances {ctx : Ctx Sig} {cert : Certificate Sig}
    {e : GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig)}
    (h : e ∈ View.instances ctx cert) : (e.1, e.2.1) ∈ ruledSlots ctx := by
  rw [View.instances_eq] at h
  rcases mem_foldl_instStep_cases ctx cert _ [] e (List.mem_reverse.mp h) with h | h
  · cases h
  · exact List.mem_reverse.mp h

variable {registry : GRuleRegistry Sig}

/-- **A step the check reads**, with the class of its slot. -/
theorem View.mem_steps_of_mem_instances {ctx : Ctx Sig} {cert : Certificate Sig}
    {lr : GLawfulProtocolRule Sig} {s : TimeMetaId} {n : Option (Node Sig)}
    (h : (lr, s, n) ∈ View.instances ctx cert) :
    (classRep (slotClasses ctx) s.val, lr, s, n) ∈ (View.of registry ctx cert).steps :=
  List.mem_map.mpr ⟨(lr, s, n), h, rfl⟩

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

theorem sameInstance_self (registry : GRuleRegistry Sig) (v : View Sig)
    (R : GLawfulProtocolRule Sig) (a : Node Sig) : sameInstance registry v R a a = true := by
  simp [sameInstance, equated]

theorem sameInstance_comm {registry : GRuleRegistry Sig} {v : View Sig}
    {R : GLawfulProtocolRule Sig} {a b : Node Sig}
    (h : sameInstance registry v R a b = true) : sameInstance registry v R b a = true := by
  simp only [sameInstance, List.all_eq_true] at h ⊢
  exact fun m hm => (Search.equated_comm _ _).trans (h m hm)

/-- **Two steps the check reads in one class**, after the condition on classes: one rule, and,
both with an instance, one instance after the definitions, parameter by parameter, as the search
equates two nodes. -/
theorem sameInstance_of_classFailure {registry : GRuleRegistry Sig} {v : View Sig}
    {ctx : Ctx Sig} (h : classFailure registry v ctx = none)
    {x y : Nat × GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig)}
    (hx : x ∈ v.steps) (hy : y ∈ v.steps) (hr : x.1 = y.1) :
    x.2.1 = y.2.1 ∧ ∀ a b, x.2.2.2 = some a → y.2.2.2 = some b →
      sameInstance registry v x.2.1 a b = true := by
  by_cases hxy : x = y
  · subst hxy
    refine ⟨rfl, fun a b ha hb => ?_⟩
    rw [ha] at hb
    cases hb
    exact sameInstance_self registry v _ a
  unfold classFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_none_iff] at h
  have hpairs := List.findSome?_eq_none_iff.mp h.2
  -- the pair in one of its orders, which the condition reads alike
  have key : ∀ p q : Nat × GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig),
      (p, q) ∈ unorderedPairs v.steps → p.1 = q.1 →
        p.2.1 = q.2.1 ∧ ∀ a b, p.2.2.2 = some a → q.2.2.2 = some b →
          sameInstance registry v p.2.1 a b = true := by
    rintro ⟨r₁, R₁, s₁, n₁⟩ ⟨r₂, R₂, s₂, n₂⟩ hp hpq
    have := hpairs _ hp
    simp only at hpq this
    subst hpq
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at this
    split at this
    · cases this
    · rename_i hR
      simp only [ne_eq, Decidable.not_not] at hR
      refine ⟨hR, fun a b ha hb => ?_⟩
      simp only at ha hb
      subst ha hb
      simp only at this
      split at this
      · assumption
      · cases this
  rcases mem_unorderedPairs_of_ne hx hy hxy with hp | hp
  · exact key x y hp hr
  · obtain ⟨hR, hs⟩ := key y x hp hr.symm
    exact ⟨hR.symm, fun a b ha hb => hR ▸ sameInstance_comm (hs b a hb ha)⟩

/-- **Every step the check reads has an instance**, after the condition on instances. -/
theorem isSome_of_instanceFailure {v : View Sig} {ctx : Ctx Sig} {cert : Certificate Sig}
    (h : instanceFailure registry v ctx cert = none)
    {x : Nat × GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig)} (hx : x ∈ v.steps) :
    x.2.2.2.isSome = true := by
  unfold instanceFailure at h
  simp only [Option.orElse_eq_or, Option.or_eq_none_iff] at h
  have := List.findSome?_eq_none_iff.mp h.1 x hx
  obtain ⟨r, R, s, n⟩ := x
  simp only at this ⊢
  split at this
  · cases this
  · rename_i hn
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Option.isNone_eq_false_iff] at hn
    exact hn.1

/-- The instance the check reads at a slot is that of a step it reads in the slot's class. -/
theorem View.mem_steps_of_stepAt {v : View Sig} {t : TimeMetaId} {R : GLawfulProtocolRule Sig}
    {a : Node Sig} (hst : v.stepAt t = some (R, a)) : ∃ t', (v.rep t, R, t', some a) ∈ v.steps := by
  unfold View.stepAt at hst
  cases hf : v.steps.find? (fun x => x.1 == v.rep t) with
  | none => simp [hf] at hst
  | some e =>
      rw [hf] at hst
      obtain ⟨r, R', t', n⟩ := e
      cases n with
      | none => simp at hst
      | some a' =>
          simp only [Option.bind_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
          obtain ⟨rfl, rfl⟩ := hst
          have hr : r = v.rep t := by simpa using List.find?_some hf
          exact ⟨t', hr ▸ List.mem_of_find?_eq_some hf⟩

/-- An instance of the class of a slot is that of a step the check reads in the class. -/
theorem View.mem_steps_of_mem_stepsAt {v : View Sig} {t : TimeMetaId}
    {R : GLawfulProtocolRule Sig} {a : Node Sig} (h : (R, a) ∈ v.stepsAt t) :
    ∃ t', (v.rep t, R, t', some a) ∈ v.steps := by
  unfold View.stepsAt at h
  obtain ⟨⟨r, R', t', n⟩, he, hx⟩ := List.mem_filterMap.mp h
  simp only at hx
  split at hx
  · rename_i hr
    cases n with
    | none => cases hx
    | some a' =>
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        exact ⟨t', beq_iff_eq.mp hr ▸ he⟩
  · cases hx

/-- **A slot in a class with a step has an instance the check reads**, after the condition on
instances: every step it reads has one. -/
theorem View.stepAt_isSome {v : View Sig} {ctx : Ctx Sig} {cert : Certificate Sig}
    (h : instanceFailure registry v ctx cert = none) {t : TimeMetaId}
    {e : Nat × GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig)} (he : e ∈ v.steps)
    (hr : e.1 = v.rep t) : (v.stepAt t).isSome = true := by
  unfold View.stepAt
  cases hf : v.steps.find? (fun x => x.1 == v.rep t) with
  | none => exact absurd (List.find?_eq_none.mp hf e he) (by simp [hr])
  | some y =>
      have hy := isSome_of_instanceFailure h (List.mem_of_find?_eq_some hf)
      obtain ⟨r, R, t', n⟩ := y
      cases n with
      | none => cases hy
      | some _ => rfl

end View

/-! ## The instances of a leaf's certificate -/

section Instances

/-- The instance of a rule's parameter in a certificate's instance of the rule, as `paramPatterns`
lists them. -/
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

/-- The instances of a leaf's certificate are its nodes', each the patterns of its rule's
parameters (`paramPatterns`). -/
theorem withNodes_params {cert : Certificate Sig} (hcert : cert.nodes = []) {X : Ctx Sig}
    {n : Node Sig} (hn : n ∈ (cert.withNodes X).nodes) :
    ∃ σ, n.params = paramPatterns n.rule σ := by
  simp only [Certificate.withNodes, hcert, List.nil_append, List.mem_reverse,
    List.mem_filterMap] at hn
  obtain ⟨c, -, hc⟩ := hn
  cases c <;> simp only [Option.some.injEq, reduceCtorEq] at hc
  subst hc
  exact ⟨_, rfl⟩

/-- **The instance `nodeAt` finds** is of the rule asked for, the patterns of its parameters. -/
theorem nodeAt_params {ctx : Ctx Sig} {cert : Certificate Sig}
    (hp : ∀ m ∈ cert.nodes, ∃ σ, m.params = paramPatterns m.rule σ)
    {lr : GLawfulProtocolRule Sig} {s : TimeMetaId} {n : Node Sig}
    (h : nodeAt ctx cert lr s = some n) : n.rule = lr ∧ ∃ σ, n.params = paramPatterns lr σ := by
  unfold nodeAt at h
  cases hf : cert.nodes.find? (fun n => n.slot == s && decide (n.rule = lr)) with
  | some m =>
      rw [hf] at h
      cases h
      have hr : n.rule = lr := by
        have := List.find?_some hf
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
        exact this.2
      obtain ⟨σ, hσ⟩ := hp n (List.mem_of_find?_eq_some hf)
      exact ⟨hr, σ, hr ▸ hσ⟩
  | none =>
      rw [hf] at h
      simp only [Option.orElse] at h
      unfold nodeByActions at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨σ, -, h⟩ := h
      split at h
      · cases h
        exact ⟨rfl, _, rfl⟩
      · cases h

/-- **A node of the leaf is an instance of its certificate.** -/
theorem mem_withNodes_of_node {cert : Certificate Sig} {X : Ctx Sig} {t : TimeMetaId}
    {n : Checker.Node Sig} (h : Constraint.node t n ∈ X) :
    (⟨t, n.rule, paramPatterns n.rule n.σ⟩ : Node Sig) ∈ (cert.withNodes X).nodes := by
  simp only [Certificate.withNodes, List.mem_append, List.mem_reverse, List.mem_filterMap]
  exact .inr ⟨_, h, rfl⟩

/-- The `ruleAt`s of a context, in two parts. -/
theorem ruledSlots_append (A B : Ctx Sig) : ruledSlots (A ++ B) = ruledSlots A ++ ruledSlots B :=
  List.filterMap_append

/-- **A leaf's expansion has a `ruleAt` for each node of its certificate**, at its slot: as many
of a rule at a slot as the certificate has instances there. -/
theorem length_nodes_le_count {cert : Certificate Sig} (hcert : cert.nodes = []) (X : Ctx Sig)
    (lr : GLawfulProtocolRule Sig) (s : TimeMetaId) :
    ((cert.withNodes X).nodes.filter fun m => m.slot == s && decide (m.rule = lr)).length ≤
      (ruledSlots (readCtx X)).count (lr, s) := by
  let f : Constraint Sig → Option (Node Sig) := fun c => match c with
    | .node s n => some ⟨s, n.rule, paramPatterns n.rule n.σ⟩
    | _ => none
  let p : Node Sig → Bool := fun m => m.slot == s && decide (m.rule = lr)
  have hn : (cert.withNodes X).nodes = (X.filterMap f).reverse := by
    simp only [Certificate.withNodes, hcert, List.nil_append]
    rfl
  rw [hn, List.filter_reverse, List.length_reverse, ← List.countP_eq_length_filter]
  have key : ∀ Y : Ctx Sig,
      (Y.filterMap f).countP p ≤ (ruledSlots (Y.flatMap Constraint.expandOne)).count (lr, s) := by
    intro Y
    induction Y with
    | nil => simp
    | cons c Y ih =>
        rw [List.flatMap_cons, ruledSlots_append, List.count_append]
        cases c with
        | node t n =>
            have hc : ruledSlots (Constraint.expandOne (.node t n)) =
                (n.rule, t) :: ruledSlots (Node.record n t).tail := by
              simp [Constraint.expandOne, Node.record, ruledSlots]
            rw [List.filterMap_cons_some (show f (.node t n) =
              some ⟨t, n.rule, paramPatterns n.rule n.σ⟩ from rfl), List.countP_cons, hc,
              List.count_cons]
            have hle : (if p ⟨t, n.rule, paramPatterns n.rule n.σ⟩ = true then 1 else 0) ≤
                (if ((n.rule, t) == (lr, s)) = true then 1 else 0) := by
              by_cases hk : p ⟨t, n.rule, paramPatterns n.rule n.σ⟩ = true
              · simp only [p, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hk
                rw [hk.1, hk.2]
                simp only [beq_self_eq_true, ite_true]
                split <;> omega
              · simp [hk]
            omega
        | _ =>
            rw [List.filterMap_cons_none rfl]
            omega
  by_cases hany : X.any Constraint.isNode = true
  · simp only [readCtx, Ctx.expand, hany, ite_true]
    exact key X
  · -- without a node, the certificate has no instance
    have hnone : X.filterMap f = [] := List.filterMap_eq_nil_iff.mpr fun c hc => by
      cases c with
      | node t n => exact absurd (List.any_eq_true.mpr ⟨_, hc, rfl⟩) hany
      | _ => rfl
    rw [hnone]
    simp

end Instances

/-! ## Where a class is placed -/

section Placed

variable {registry : GRuleRegistry Sig}

/-- **A class with a step is placed where the step there stands for it.** -/
theorem Group.placedB_of_nodes {w : List (StepD Sig)} {g : Group Sig} {k : Nat}
    (hp : g.placedB registry w k = true) (hn : g.nodes ≠ []) :
    ∃ r' st', stepRuleAt? registry w k = some (r', st') ∧
      g.placedAtStep registry.theory r' st' = true := by
  unfold Group.placedB Group.stateOnly at hp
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
  unfold Group.placedB Group.stateOnly at hp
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

/-! ## The realization of a solved leaf, class by class -/

section Realization

variable {registry : GRuleRegistry Sig} {D : CriteriaData Sig}

/-- **The context the solved check and the construction read** of the leaf `X` with the
certificate `cert`: its expansion, with the equations between the instances of one step. -/
abbrev leafRead (registry : GRuleRegistry Sig) (X : Ctx Sig) (cert : Certificate Sig) : Ctx Sig :=
  instanceEquations registry (readCtx X) (cert.withNodes X) ++ readCtx X

/-- **The solved check's view** of the leaf `X` with the certificate `cert`. -/
abbrev leafView (registry : GRuleRegistry Sig) (X : Ctx Sig) (cert : Certificate Sig) :
    View Sig :=
  View.of registry (leafRead registry X cert) (cert.withNodes X)

/-- **A leaf the solved check accepts, with the state the construction ends with on it**: the
certificate has no instance of its own (`certificateOf_nodes`), the construction assembled the
classes `gs` and keeps its invariant for them, the classes of the slots are the leaf's, and the
leaf passes the conditions of the check that the realization reads: equations and sorts,
classes and instances, the steps' instances, and the attacker facts. -/
structure SolvedBuilt (registry : GRuleRegistry Sig) (D : CriteriaData Sig) (X : Ctx Sig)
    (cert : Certificate Sig) (gs : List (Group Sig)) (s : Built Sig) : Prop where
  nodes : cert.nodes = []
  groups : groups registry (leafRead registry X cert) (cert.withNodes X)
    (valuation registry (leafRead registry X cert)) = .ok gs
  sound : s.Sound registry D gs
  classes : slotClasses (leafRead registry X cert) = slotClasses X
  noEquationFailure : equationFailure registry (leafView registry X cert) (readCtx X) = none
  noClassFailure :
    classFailure registry (leafView registry X cert) (leafRead registry X cert) = none
  noInstanceFailure :
    instanceFailure registry (leafView registry X cert) (leafRead registry X cert)
      (cert.withNodes X) = none
  noActionFailure :
    actionFailure registry (leafView registry X cert) (leafRead registry X cert) = none
  noExplainedFailure :
    explainedFailure registry D (leafView registry X cert) (leafRead registry X cert)
      (cert.withNodes X) = none

variable {X : Ctx Sig} {cert : Certificate Sig} {gs : List (Group Sig)} {s : Built Sig}

namespace SolvedBuilt

variable (h : SolvedBuilt registry D X cert gs s)
include h

/-- Every step of the built trace is of a rule of the registry. -/
theorem rules : ∀ st ∈ s.steps.reverse, (registry.rules[st.rule]?).isSome = true :=
  fun st hst => h.sound.rules st (List.mem_reverse.mp hst)

/-- **The step at the time point of a class with a step**: of the class's rule, with the values
the class's instance `n₀` gives the rule's parameters, up to the normalizer, `n₀` being the
instance `nodeAt` finds for a `ruleAt` of the class. -/
theorem step {k : Nat} {R : GLawfulProtocolRule Sig} {t : TimeMetaId}
    (hp : (classRep (slotClasses X) t.val, k) ∈ s.points)
    (hR : Constraint.ruleAt R t ∈ leafRead registry X cert) :
    ∃ st n₀ slot₀, stepRuleAt? registry s.steps.reverse k = some (R, st) ∧
      (R, slot₀) ∈ ruledSlots (leafRead registry X cert) ∧
      classRep (slotClasses (leafRead registry X cert)) slot₀.val =
        classRep (slotClasses (leafRead registry X cert)) t.val ∧
      nodeAt (leafRead registry X cert) (cert.withNodes X) R slot₀ = some n₀ ∧
      ∀ x ∈ R.rule.params, registry.theory.normTerm (st.valuation x) =
        registry.theory.normTerm
          ((n₀.inst x).eval (valuation registry (leafRead registry X cert))) := by
  rw [← h.classes] at hp
  obtain ⟨g, hg, hgrep, hpl⟩ := h.sound.placed _ hp
  obtain ⟨nodes, hm, rfl⟩ := groups_eq h.groups
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hg
  have hgn : (Group.of registry.theory (leafRead registry X cert)
      (slotClasses (leafRead registry X cert)) (valuation registry (leafRead registry X cert))
      nodes r).nodes = dedupSteps registry.theory (nodes.filter fun x =>
        classRep (slotClasses (leafRead registry X cert)) x.1 == r) := rfl
  have hr : r = classRep (slotClasses (leafRead registry X cert)) t.val := hgrep
  subst hr
  -- the `ruleAt` is a step of the class
  have hRs : (R, t) ∈ ruledSlots (leafRead registry X cert) :=
    List.mem_filterMap.mpr ⟨_, hR, rfl⟩
  obtain ⟨x, hx, hfx⟩ := (mapExcept_ok hm).1 _ hRs
  obtain ⟨n, i, -, -, rfl⟩ := ruledStep_eq hfx
  have hxm : (t.val, R, (⟨i, n.params.map (·.eval (valuation registry (leafRead registry X cert)))⟩ :
      StepD Sig)) ∈ nodes.filter fun x => classRep (slotClasses (leafRead registry X cert)) x.1 ==
        classRep (slotClasses (leafRead registry X cert)) t.val :=
    List.mem_filter.mpr ⟨hx, beq_self_eq_true _⟩
  obtain ⟨y, hy0, hyR, -⟩ := exists_mem_dedupSteps hxm
  have hy := hgn ▸ hy0
  -- so the class is placed at a step that stands for its one step
  obtain ⟨r', st', hst, hpa⟩ := Group.placedB_of_nodes hpl (List.ne_nil_of_mem hy)
  obtain ⟨-, hr', hagree⟩ := Group.placedAtStep_single hpa hy
  -- the kept step is the step of a `ruleAt` of the class, with `nodeAt`'s instance
  obtain ⟨hmn, hmc⟩ := List.mem_filter.mp (mem_of_mem_dedupSteps hy0)
  obtain ⟨⟨lr, s₀⟩, hs₀, hfs₀⟩ := (mapExcept_ok hm).2 _ hmn
  obtain ⟨n₀, i₀, hn₀, -, heq⟩ := ruledStep_eq hfs₀
  subst heq
  simp only at hyR hr' hagree hmc
  subst hyR hr'
  obtain ⟨-, σ, hσ⟩ := nodeAt_params (fun m hm => withNodes_params h.nodes hm) hn₀
  have hrule := (nodeAt_params (fun m hm => withNodes_params h.nodes hm) hn₀).1
  refine ⟨st', n₀, s₀, hst, hs₀, by simpa using hmc, hn₀, fun x hx => ?_⟩
  rw [hagree x hx, hσ, valuation_of_paramPatterns hx]
  have hinst : n₀.inst x = σ x := by
    have : n₀ = ⟨n₀.slot, n₀.rule, n₀.params⟩ := rfl
    rw [this, hσ, hrule]
    exact inst_of_paramPatterns hx
  rw [hinst]

/-- **Every instance the check reads in a class agrees with the class's**: its rule is the
class's, and its patterns at the rule's parameters have the normal forms of `n₀`'s, the instance
`nodeAt` finds for a `ruleAt` of the class (the condition on classes and instances, which
equates them as the search does: one value, or equal modulo the theory). -/
theorem eval_inst {e : Nat × GLawfulProtocolRule Sig × TimeMetaId × Option (Node Sig)}
    (he : e ∈ (leafView registry X cert).steps) {a : Node Sig} (ha : e.2.2.2 = some a)
    {R : GLawfulProtocolRule Sig} {slot₀ : TimeMetaId} {n₀ : Node Sig}
    (hR : (R, slot₀) ∈ ruledSlots (leafRead registry X cert))
    (hrep : classRep (slotClasses (leafRead registry X cert)) slot₀.val = e.1)
    (hn₀ : nodeAt (leafRead registry X cert) (cert.withNodes X) R slot₀ = some n₀) :
    e.2.1 = R ∧ ∀ x ∈ R.rule.params,
      registry.theory.normTerm ((a.inst x).eval (valuation registry (leafRead registry X cert))) =
        registry.theory.normTerm
          ((n₀.inst x).eval (valuation registry (leafRead registry X cert))) := by
  have h₀ := View.mem_steps_of_mem_instances (registry := registry)
    (View.mem_instances_nodeAt (cert := cert.withNodes X) hR)
  rw [hn₀] at h₀
  obtain ⟨hRe, hs⟩ := sameInstance_of_classFailure h.noClassFailure he h₀ hrep.symm
  simp only at hRe hs
  refine ⟨hRe, fun x hx => ?_⟩
  have := hs a n₀ ha rfl
  simp only [sameInstance, List.all_eq_true] at this
  exact normEval_of_equated (this x (hRe ▸ hx))

omit h in
/-- **A pattern of a rule's fact, read through an instance the check finds equal to `F` after the
definitions**: under the construction's valuation, `F` is the rule's fact under the values of a
step that agrees with the instance at the rule's parameters, up to the normalizer. -/
theorem evalT_of_resFact {R : GLawfulProtocolRule Sig} {P F : GFactPattern Sig}
    (hP : ∀ x ∈ P.metas, x ∈ R.rule.params) {a : Node Sig} {ρ : Sig.TermValuation}
    (hagree : ∀ x ∈ R.rule.params, registry.theory.normTerm
      ((a.inst x).eval (valuation registry (leafRead registry X cert))) =
        registry.theory.normTerm (ρ x))
    (hF : (leafView registry X cert).resFact (P.subst a.inst) =
      (leafView registry X cert).resFact F) :
    F.evalT registry.theory (valuation registry (leafRead registry X cert)) =
      P.evalT registry.theory ρ := by
  rw [← evalT_eq_of_resFact hF]
  have := GFactPattern.evalT_congr_normal registry.theory P (ρ₁ := fun x =>
    (a.inst x).eval (valuation registry (leafRead registry X cert))) (ρ₂ := ρ)
    fun x hx => hagree x (hP x hx)
  unfold GFactPattern.evalT at this ⊢
  rw [GFactPattern.eval_subst]
  exact this

/-- **The step at the time point of a slot, for an instance the check reads in its class**: of
the instance's rule, and its values agree with the instance's at the rule's parameters, up to
the normalizer. -/
theorem stepAt {k : Nat} {t : TimeMetaId} (hp : (classRep (slotClasses X) t.val, k) ∈ s.points)
    {R : GLawfulProtocolRule Sig} {a : Node Sig}
    (hst : (R, a) ∈ (leafView registry X cert).stepsAt t) :
    ∃ st, stepRuleAt? registry s.steps.reverse k = some (R, st) ∧
      ∀ x ∈ R.rule.params, registry.theory.normTerm
        ((a.inst x).eval (valuation registry (leafRead registry X cert))) =
          registry.theory.normTerm (st.valuation x) := by
  obtain ⟨t', he⟩ := View.mem_steps_of_mem_stepsAt hst
  obtain ⟨⟨lr, t'', n'⟩, hi, heq⟩ := List.mem_map.mp he
  simp only [Prod.mk.injEq] at heq
  obtain ⟨hrep', rfl, rfl, rfl⟩ := heq
  have hR : Constraint.ruleAt lr t'' ∈ leafRead registry X cert := by
    have := View.mem_ruledSlots_of_mem_instances hi
    obtain ⟨c, hc, hcr⟩ := List.mem_filterMap.mp this
    cases c <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hcr
    obtain ⟨rfl, rfl⟩ := hcr
    exact hc
  have hp' : (classRep (slotClasses X) t''.val, k) ∈ s.points := by
    rw [← h.classes] at hp ⊢
    have : classRep (slotClasses (leafRead registry X cert)) t''.val =
        classRep (slotClasses (leafRead registry X cert)) t.val := hrep'
    rw [this]
    exact hp
  obtain ⟨st, n₀, slot₀, hst', hs₀, hrep₀, hn₀, hagree⟩ := h.step hp' hR
  obtain ⟨-, hinst⟩ := h.eval_inst he rfl hs₀ (hrep₀.trans hrep') hn₀
  exact ⟨st, hst', fun x hx => by rw [hinst x hx, hagree x hx]⟩

/-- **A premise the check reads at a slot is a premise of the step at its time point.** -/
theorem premise {k : Nat} {t : TimeMetaId} (hp : (classRep (slotClasses X) t.val, k) ∈ s.points)
    {R : GLawfulProtocolRule Sig} {a : Node Sig}
    (hst : (R, a) ∈ (leafView registry X cert).stepsAt t) {F : GFactPattern Sig}
    (hF : ((leafView registry X cert).premises R a).contains
      ((leafView registry X cert).resFact F) = true) :
    ∃ st, stepRuleAt? registry s.steps.reverse k = some (R, st) ∧
      F.evalT registry.theory (valuation registry (leafRead registry X cert)) ∈
        premisesOf registry.theory R st.valuation := by
  obtain ⟨st, hst', hagree⟩ := h.stepAt hp hst
  obtain ⟨P, hP, hPF⟩ := List.mem_map.mp (List.contains_iff_mem.mp hF)
  refine ⟨st, hst', ?_⟩
  rw [evalT_of_resFact (fun x hx => Checker.Node.mem_params_of_premise (n := ⟨R, []⟩) hP x hx)
    hagree hPF]
  exact List.mem_map.mpr ⟨P, hP, rfl⟩

/-- **A conclusion the check reads at a slot is a conclusion of the step at its time point.** -/
theorem conclusion {k : Nat} {t : TimeMetaId}
    (hp : (classRep (slotClasses X) t.val, k) ∈ s.points) {R : GLawfulProtocolRule Sig}
    {a : Node Sig} (hst : (R, a) ∈ (leafView registry X cert).stepsAt t)
    {F : GFactPattern Sig}
    (hF : ((leafView registry X cert).conclusions R a).contains
      ((leafView registry X cert).resFact F) = true) :
    ∃ st, stepRuleAt? registry s.steps.reverse k = some (R, st) ∧
      F.evalT registry.theory (valuation registry (leafRead registry X cert)) ∈
        conclusionsOf registry.theory R st.valuation := by
  obtain ⟨st, hst', hagree⟩ := h.stepAt hp hst
  obtain ⟨P, hP, hPF⟩ := List.mem_map.mp (List.contains_iff_mem.mp hF)
  refine ⟨st, hst', ?_⟩
  rw [evalT_of_resFact
    (fun x hx => Checker.Node.mem_params_of_conclusion (n := ⟨R, []⟩) hP x hx) hagree hPF]
  exact List.mem_map.mpr ⟨P, hP, rfl⟩

omit h in
/-- **An action of a rule, read through an instance the check finds equal to `A` after the
definitions**: under the construction's valuation, `A` is the rule's action under the values of a
step that agrees with the instance at the rule's parameters, up to the normalizer. -/
theorem act_evalT_of_resAct {R : GLawfulProtocolRule Sig} {P A : GActionPattern Sig}
    (hP : ∀ x ∈ P.metas, x ∈ R.rule.params) {a : Node Sig} {ρ : Sig.TermValuation}
    (hagree : ∀ x ∈ R.rule.params, registry.theory.normTerm
      ((a.inst x).eval (valuation registry (leafRead registry X cert))) =
        registry.theory.normTerm (ρ x))
    (hA : (leafView registry X cert).resAct (P.subst a.inst) =
      (leafView registry X cert).resAct A) :
    A.evalT registry.theory (valuation registry (leafRead registry X cert)) =
      P.evalT registry.theory ρ := by
  rw [← act_evalT_eq_of_resAct hA]
  have := GActionPattern.evalT_congr_normal registry.theory P (ρ₁ := fun x =>
    (a.inst x).eval (valuation registry (leafRead registry X cert))) (ρ₂ := ρ)
    fun x hx => hagree x (hP x hx)
  unfold GActionPattern.evalT at this ⊢
  rw [GActionPattern.eval_subst]
  exact this

/-- **An action an instance the check reads at a slot logs is logged by the step at its time
point**: the instance logs it argument by argument, `equated` after the definitions
(`logsAction`), so it has the normal form of the rule's action under the step's values. -/
theorem action {k : Nat} {t : TimeMetaId} (hp : (classRep (slotClasses X) t.val, k) ∈ s.points)
    {R : GLawfulProtocolRule Sig} {a : Node Sig}
    (hst : (R, a) ∈ (leafView registry X cert).stepsAt t) {A : GActionPattern Sig}
    (hA : logsAction registry (leafView registry X cert) R a A = true) :
    ∃ st, stepRuleAt? registry s.steps.reverse k = some (R, st) ∧
      A.evalT registry.theory (valuation registry (leafRead registry X cert)) ∈
        (stepView registry.theory R st).label := by
  obtain ⟨st, hst', hagree⟩ := h.stepAt hp hst
  obtain ⟨P, hP, hPA⟩ := List.any_eq_true.mp hA
  refine ⟨st, hst', ?_⟩
  -- the action has the normal form of the instance's, argument by argument
  have heq : (P.subst a.inst).evalT registry.theory
        (valuation registry (leafRead registry X cert)) =
      A.evalT registry.theory (valuation registry (leafRead registry X cert)) := by
    split at hPA
    · rename_i eqs heqs
      exact GActionPattern.evalT_eq_of_argEquations registry.theory heqs fun e he =>
        normEval_of_equated (List.all_eq_true.mp hPA e he)
    · cases hPA
  rw [← heq, act_evalT_of_resAct
    (fun x hx => Checker.Node.mem_params_of_action (n := ⟨R, []⟩) hP x hx) hagree rfl]
  exact List.mem_map.mpr ⟨P, hP, rfl⟩

/-- **A slot whose class has a step has an instance the check reads.** -/
theorem stepAt_isSome {t : TimeMetaId}
    (hstep : ∃ R t', Constraint.ruleAt R t' ∈ leafRead registry X cert ∧
      classRep (slotClasses X) t'.val = classRep (slotClasses X) t.val) :
    ((leafView registry X cert).stepAt t).isSome = true := by
  obtain ⟨R, t', hR, hrep⟩ := hstep
  have he := View.mem_steps_of_mem_instances (registry := registry)
    (View.mem_instances_nodeAt (cert := cert.withNodes X)
      (List.mem_filterMap.mpr ⟨_, hR, rfl⟩ : (R, t') ∈ ruledSlots (leafRead registry X cert)))
  refine View.stepAt_isSome h.noInstanceFailure he ?_
  simp only [View.rep, leafView, View.of, h.classes]
  exact hrep

/-- The condition on the steps' instances, at one constraint of the context it reads. -/
theorem instanceFailure_at {c : Constraint Sig} (hc : c ∈ leafRead registry X cert) :
    (let v := leafView registry X cert
     let ofStep := fun (s : TimeMetaId) (has : GLawfulProtocolRule Sig → Node Sig → Bool) =>
       if (v.stepsAt s).any fun (R, n) => has R n then none else some (Failure.notOfStep c)
     match c with
     | .premiseAt F s => ofStep s fun R n => (v.premises R n).contains (v.resFact F)
     | .frPremise t s => ofStep s fun R n => (v.premises R n).contains (v.resFact (.Fr t))
     | .conclusionAt F s =>
         if (v.stepAt s).isNone &&
             concludedOnTheWay v (leafRead registry X cert) (cert.withNodes X) (v.resFact F)
               (some s) then none
         else ofStep s fun R n => (v.conclusions R n).contains (v.resFact F)
     | .factInState F s =>
         match v.stepAt s with
         | some _ => ofStep s fun R n => (v.premises R n).contains (v.resFact F)
         | none => none
     | _ => none) = none := by
  have hI := h.noInstanceFailure
  unfold instanceFailure at hI
  simp only [Option.orElse_eq_or, Option.or_eq_none_iff] at hI
  exact List.findSome?_eq_none_iff.mp hI.2.1 c hc

omit h in
/-- What a test of the check that fails unless a member of a list passes says, where it does
not fail: a member passes.  (The condition on the steps' instances reads a step's premise so,
against the instances of its class; the condition on observed actions an action.) -/
theorem exists_of_ite_any {α β : Type} {L : List α} {p : α → Bool} {b : β}
    (hc : (if L.any p then none else some b) = none) : ∃ x ∈ L, p x = true := by
  split at hc
  · exact List.any_eq_true.mp (by assumption)
  · cases hc

/-- **A rule the leaf records at a slot is the rule of the step at its time point.** -/
theorem holdsB_ruleAt {R : GLawfulProtocolRule Sig} {t : TimeMetaId}
    (hc : Constraint.ruleAt R t ∈ X) {iv : TimeValuation}
    (hp : (classRep (slotClasses X) t.val, iv t) ∈ s.points) (tv : Sig.TermValuation)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.ruleAt R t).holdsB registry s.steps.reverse tv iv π = true := by
  obtain ⟨st, -, -, hst, -⟩ := h.step hp (List.mem_append_right _ (Ctx.mem_expand_of_mem hc rfl))
  simp only [Constraint.holdsB]
  rw [stepB_eq h.rules hst]
  simp

/-- **A node of the leaf is the step at its slot's time point**: its rule, with its instance's
values at the rule's parameters, up to the normalizer. -/
theorem holdsB_node {t : TimeMetaId} {n : Checker.Node Sig} (hc : Constraint.node t n ∈ X)
    {iv : TimeValuation} (hp : (classRep (slotClasses X) t.val, iv t) ∈ s.points)
    {tv : Sig.TermValuation}
    (htv : ∀ m ∈ n.metas, tv m = valuation registry (leafRead registry X cert) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.node t n).holdsB registry s.steps.reverse tv iv π = true := by
  have hany : X.any Constraint.isNode = true := List.any_eq_true.mpr ⟨_, hc, rfl⟩
  have hread : readCtx X = X.flatMap Constraint.expandOne := by
    simp only [readCtx, Ctx.expand, hany, ite_true]
  have hR : Constraint.ruleAt n.rule t ∈ leafRead registry X cert :=
    List.mem_append_right _ (hread ▸ List.mem_flatMap.mpr
      ⟨_, hc, by simp [Constraint.expandOne, Node.record]⟩)
  obtain ⟨st, n₀, slot₀, hst, hs₀, hrep₀, hn₀, hagree⟩ := h.step hp hR
  -- the node's instance is one the check reads, in the class
  have hcount : ((cert.withNodes X).nodes.filter fun m =>
      m.slot == t && decide (m.rule = n.rule)).length ≤
        (ruledSlots (leafRead registry X cert)).count (n.rule, t) := by
    have := length_nodes_le_count h.nodes X n.rule t
    rw [ruledSlots_append, List.count_append]
    omega
  have hi := View.mem_instances_of_mem_nodes (ctx := leafRead registry X cert)
    (mem_withNodes_of_node (cert := cert) hc) hcount
  have he := View.mem_steps_of_mem_instances (registry := registry) hi
  obtain ⟨-, hinst⟩ := h.eval_inst he rfl hs₀ hrep₀ hn₀
  simp only [Constraint.holdsB]
  rw [stepB_eq h.rules hst]
  simp only [decide_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
  intro x hx
  rw [hagree x hx, ← hinst x hx, inst_of_paramPatterns hx,
    GTermPattern.eval_congr (n.σ x) fun m hm => htv m (Checker.Node.mem_metas_of_param hx hm)]

/-- **A premise the leaf records at a slot is a premise of the step at its time point.** -/
theorem holdsB_premiseAt {F : GFactPattern Sig} {t : TimeMetaId}
    (hc : Constraint.premiseAt F t ∈ X) {iv : TimeValuation}
    (hp : (classRep (slotClasses X) t.val, iv t) ∈ s.points) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ F.metas, tv m = valuation registry (leafRead registry X cert) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.premiseAt F t).holdsB registry s.steps.reverse tv iv π = true := by
  have := h.instanceFailure_at (List.mem_append_right _ (Ctx.mem_expand_of_mem hc rfl))
  obtain ⟨⟨R, a⟩, hst, hF⟩ := exists_of_ite_any this
  obtain ⟨st, hst', hmem⟩ := h.premise hp hst hF
  simp only [Constraint.holdsB]
  rw [stepB_eq h.rules hst', GFactPattern.evalT_congr registry.theory F htv]
  exact List.contains_iff_mem.mpr hmem

/-- **A fresh-name premise the leaf records at a slot is a premise of the step at its time
point.** -/
theorem holdsB_frPremise {u : Sig.GTermPattern} {t : TimeMetaId}
    (hc : Constraint.frPremise u t ∈ X) {iv : TimeValuation}
    (hp : (classRep (slotClasses X) t.val, iv t) ∈ s.points) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ u.metas, tv m = valuation registry (leafRead registry X cert) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.frPremise u t).holdsB registry s.steps.reverse tv iv π = true := by
  have := h.instanceFailure_at (List.mem_append_right _ (Ctx.mem_expand_of_mem hc rfl))
  obtain ⟨⟨R, a⟩, hst, hF⟩ := exists_of_ite_any this
  obtain ⟨st, hst', hmem⟩ := h.premise hp hst hF
  simp only [Constraint.holdsB]
  rw [stepB_eq h.rules hst', GFactPattern.evalT_congr registry.theory (.Fr u) htv]
  exact List.contains_iff_mem.mpr hmem

/-- **A fact the leaf places in the state at a slot of a class with a step is in the state at its
time point**: it is a premise of the step there (the condition on instances), which fires in the
state before it. -/
theorem holdsB_factInState {F : GFactPattern Sig} {t : TimeMetaId}
    (hc : Constraint.factInState F t ∈ X) {iv : TimeValuation}
    (hp : (classRep (slotClasses X) t.val, iv t) ∈ s.points)
    (hstep : ∃ R t', Constraint.ruleAt R t' ∈ leafRead registry X cert ∧
      classRep (slotClasses X) t'.val = classRep (slotClasses X) t.val)
    {tv : Sig.TermValuation}
    (htv : ∀ m ∈ F.metas, tv m = valuation registry (leafRead registry X cert) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.factInState F t).holdsB registry s.steps.reverse tv iv π = true := by
  obtain ⟨⟨R₀, a₀⟩, hst₀⟩ := Option.isSome_iff_exists.mp (h.stepAt_isSome hstep)
  have := h.instanceFailure_at (List.mem_append_right _ (Ctx.mem_expand_of_mem hc rfl))
  simp only [hst₀] at this
  obtain ⟨⟨R, a⟩, hst, hF⟩ := exists_of_ite_any this
  obtain ⟨st, hst', hmem⟩ := h.premise hp hst hF
  obtain ⟨S, hS, hin⟩ := premise_mem_stateAtD h.sound.replays hst' hmem
  simp only [Constraint.holdsB, hS]
  rw [GFactPattern.evalT_congr registry.theory F htv]
  exact hin

/-- The class of the slot `t`, as the construction assembles it, placed at the time point `k`. -/
theorem group {k : Nat} {t : TimeMetaId} (hp : (classRep (slotClasses X) t.val, k) ∈ s.points) :
    ∃ nodes, mapExcept (ruledStep registry (leafRead registry X cert) (cert.withNodes X)
        (valuation registry (leafRead registry X cert))) (ruledSlots (leafRead registry X cert)) =
          .ok nodes ∧
      (Group.of registry.theory (leafRead registry X cert) (slotClasses (leafRead registry X cert))
        (valuation registry (leafRead registry X cert)) nodes
        (classRep (slotClasses (leafRead registry X cert)) t.val)).placedB registry
          s.steps.reverse k = true := by
  rw [← h.classes] at hp
  obtain ⟨g, hg, hgrep, hpl⟩ := h.sound.placed _ hp
  obtain ⟨nodes, hm, rfl⟩ := groups_eq h.groups
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp hg
  have hr : r = classRep (slotClasses (leafRead registry X cert)) t.val := hgrep
  subst hr
  exact ⟨nodes, hm, hpl⟩

/-- **A conclusion the leaf records at a slot is a conclusion of the step at its time point**: of
the class's step, as the condition on instances reads it, or, for a class without a step, of the
step the class is placed at. -/
theorem holdsB_conclusionAt {F : GFactPattern Sig} {t : TimeMetaId}
    (hc : Constraint.conclusionAt F t ∈ X) {iv : TimeValuation}
    (hp : (classRep (slotClasses X) t.val, iv t) ∈ s.points) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ F.metas, tv m = valuation registry (leafRead registry X cert) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.conclusionAt F t).holdsB registry s.steps.reverse tv iv π = true := by
  have hcr : Constraint.conclusionAt F t ∈ leafRead registry X cert :=
    List.mem_append_right _ (Ctx.mem_expand_of_mem hc rfl)
  by_cases hstep : ∃ R t', Constraint.ruleAt R t' ∈ leafRead registry X cert ∧
      classRep (slotClasses X) t'.val = classRep (slotClasses X) t.val
  · have hsome := h.stepAt_isSome hstep
    have := h.instanceFailure_at hcr
    simp only [Option.isNone_eq_false_iff.mpr hsome, Bool.false_and,
      Bool.false_eq_true, ite_false] at this
    obtain ⟨⟨R, a⟩, hst, hF⟩ := exists_of_ite_any this
    obtain ⟨st, hst', hmem⟩ := h.conclusion hp hst hF
    simp only [Constraint.holdsB]
    rw [stepB_eq h.rules hst', GFactPattern.evalT_congr registry.theory F htv]
    exact List.contains_iff_mem.mpr hmem
  · -- a class without a step: the step it is placed at concludes what it records
    obtain ⟨nodes, hm, hpl⟩ := h.group hp
    have hnil : (Group.of registry.theory (leafRead registry X cert)
        (slotClasses (leafRead registry X cert)) (valuation registry (leafRead registry X cert))
        nodes (classRep (slotClasses (leafRead registry X cert)) t.val)).nodes = [] := by
      show dedupSteps _ _ = []
      rw [List.filter_eq_nil_iff.mpr fun x hx => ?_]
      · rfl
      obtain ⟨⟨lr, s'⟩, hs', hfx⟩ := (mapExcept_ok hm).2 _ hx
      obtain ⟨n', i', -, -, rfl⟩ := ruledStep_eq hfx
      obtain ⟨c, hcm, hcr'⟩ := List.mem_filterMap.mp hs'
      cases c <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hcr'
      obtain ⟨rfl, rfl⟩ := hcr'
      intro hrep
      refine hstep ⟨_, _, hcm, ?_⟩
      rw [← h.classes]
      simpa using hrep
    have hconc : (t.val, F.evalT registry.theory (valuation registry (leafRead registry X cert))) ∈
        (Group.of registry.theory (leafRead registry X cert)
          (slotClasses (leafRead registry X cert)) (valuation registry (leafRead registry X cert))
          nodes (classRep (slotClasses (leafRead registry X cert)) t.val)).concluded :=
      List.mem_filterMap.mpr ⟨_, List.mem_reverse.mpr hcr, by simp⟩
    obtain ⟨r', st', hst', -, hcon⟩ := Group.placedB_of_stepless hpl hnil
      (.inr (List.ne_nil_of_mem hconc))
    simp only [Constraint.holdsB]
    rw [stepB_eq h.rules hst', GFactPattern.evalT_congr registry.theory F htv]
    exact List.contains_iff_mem.mpr (hcon _ hconc)

/-- **A sort condition of the leaf holds under the realization's values**, on a carrier whose
constructors are structural (the condition on equations and sorts). -/
theorem holdsB_termCondition (hs : registry.theory.constructorStructural = true)
    {c : GTermCondition Sig.toGTermSignature} (hc : Constraint.termCondition c ∈ X)
    {tv : Sig.TermValuation}
    (htv : ∀ m ∈ c.metas, tv m = valuation registry (leafRead registry X cert) m)
    (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.termCondition c).holdsB registry s.steps.reverse tv iv π = true := by
  have hE := h.noEquationFailure
  unfold equationFailure at hE
  have := List.findSome?_eq_none_iff.mp hE _ (Ctx.mem_expand_of_mem hc rfl)
  have hsort : sortMet (leafView registry X cert) c = true := by
    cases hm : sortMet (leafView registry X cert) c
    · simp [hm] at this
    · rfl
  simp only [Constraint.holdsB]
  rw [condB_congr htv]
  exact condB_of_sortMet hs hsort

/-- **An action the leaf observes at a slot is logged by the step at its time point**: the class's
step, whose instance logs it (the condition on observed actions), or, for a class without a step,
the step the class is placed at. -/
theorem holdsB_action {A : GActionPattern Sig} {t : TimeMetaId}
    (hc : Constraint.formula (.atom true (.action A t)) ∈ X) {iv : TimeValuation}
    (hp : (classRep (slotClasses X) t.val, iv t) ∈ s.points) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ A.metas, tv m = valuation registry (leafRead registry X cert) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.formula (.atom true (.action A t))).holdsB registry s.steps.reverse tv iv π =
      true := by
  have hcr : Constraint.formula (.atom true (.action A t)) ∈ leafRead registry X cert :=
    List.mem_append_right _ (Ctx.mem_expand_of_mem hc rfl)
  -- the step that logs the action, with its label
  suffices hlog : ∃ R st, stepRuleAt? registry s.steps.reverse (iv t) = some (R, st) ∧
      A.evalT registry.theory (valuation registry (leafRead registry X cert)) ∈
        (stepView registry.theory R st).label by
    obtain ⟨R, st, hst, hmem⟩ := hlog
    have hL : (labelsD registry s.steps.reverse)[iv t]? =
        some (stepView registry.theory R st).label := by
      simp [labelsD, List.getElem?_map, getElem?_instances h.rules, hst, stepView]
    simp only [Constraint.holdsB, formulaB, adjacentSlots?, TraceEval.evalG, TraceEval.atomB,
      ite_true, hL]
    rw [GActionPattern.evalT_congr registry.theory A htv, List.contains_iff_mem.mpr hmem]
  by_cases hstep : ∃ R t', Constraint.ruleAt R t' ∈ leafRead registry X cert ∧
      classRep (slotClasses X) t'.val = classRep (slotClasses X) t.val
  · obtain ⟨⟨R₀, a₀⟩, hst₀⟩ := Option.isSome_iff_exists.mp (h.stepAt_isSome hstep)
    have hA := h.noActionFailure
    unfold actionFailure at hA
    have := List.findSome?_eq_none_iff.mp hA _ hcr
    simp only [hst₀] at this
    obtain ⟨⟨R, a⟩, hst, hin⟩ := exists_of_ite_any this
    obtain ⟨st, hst', hmem⟩ := h.action hp hst hin
    exact ⟨R, st, hst', hmem⟩
  · -- a class without a step: the step it is placed at logs what it observes
    obtain ⟨nodes, hm, hpl⟩ := h.group hp
    have hnil : (Group.of registry.theory (leafRead registry X cert)
        (slotClasses (leafRead registry X cert)) (valuation registry (leafRead registry X cert))
        nodes (classRep (slotClasses (leafRead registry X cert)) t.val)).nodes = [] := by
      show dedupSteps _ _ = []
      rw [List.filter_eq_nil_iff.mpr fun x hx => ?_]
      · rfl
      obtain ⟨⟨lr, s'⟩, hs', hfx⟩ := (mapExcept_ok hm).2 _ hx
      obtain ⟨n', i', -, -, rfl⟩ := ruledStep_eq hfx
      obtain ⟨c, hcm, hcr'⟩ := List.mem_filterMap.mp hs'
      cases c <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hcr'
      obtain ⟨rfl, rfl⟩ := hcr'
      intro hrep
      refine hstep ⟨_, _, hcm, ?_⟩
      rw [← h.classes]
      simpa using hrep
    have hact : (t.val, A.evalT registry.theory (valuation registry (leafRead registry X cert))) ∈
        (Group.of registry.theory (leafRead registry X cert)
          (slotClasses (leafRead registry X cert)) (valuation registry (leafRead registry X cert))
          nodes (classRep (slotClasses (leafRead registry X cert)) t.val)).actions :=
      List.mem_filterMap.mpr ⟨_, List.mem_reverse.mpr hcr, by simp⟩
    obtain ⟨r', st', hst', hlog, -⟩ := Group.placedB_of_stepless hpl hnil
      (.inl (List.ne_nil_of_mem hact))
    exact ⟨r', st', hst', hlog _ hact⟩

/-- **A solved leaf has no chain between two terms** (the condition on attacker facts: no
condition says when one is solved). -/
theorem kdChain_not_mem {a b : Sig.GTermPattern} {c d : TimeMetaId} :
    Constraint.kdChain a c b d ∉ X := fun hc => by
  have hE := h.noExplainedFailure
  unfold explainedFailure at hE
  simp only [Option.orElse_eq_or, Option.or_eq_none_iff] at hE
  have := List.findSome?_eq_none_iff.mp hE.1 _
    (List.mem_append_right _ (Ctx.mem_expand_of_mem hc rfl))
  simp at this

end SolvedBuilt

end Realization

/-! ## The realization the construction records -/

section Recorded

variable {registry : GRuleRegistry Sig}

/-- **The classes of a context's slots are those of its expansion**: a node's record, and the
ordering an edge or a chain adds, have no slot equality.  (The same as `slotClasses_expand`, in
`Completeness.lean`, stated for the expansion the readers read.) -/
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

end Recorded

end Tamalean.Core.Refutation.SolvedForm
