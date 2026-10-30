import Tamalean.Core.Search.SolvedFormSound
import Tamalean.Core.Normalized.NodeSound
import Tamalean.Core.Search.GoalReader

/-!
# The realization of a solved leaf: what the layout and the solved check give

The construction (`Layout.lean`) reads a trace off a leaf: one step for each class of the leaf's
slots, at a position of its own (`laidPos`), and the realization gives every slot its class's
position (`laidRealization`).  The solved check (`SolvedCheck.lean`) reads the same leaf after
its definitions, between the classes of its slots, with the same instances, the nodes'.  This
file proves what the two give together: the trace realizes the leaf's constraints at its steps,
under the construction's valuation (`Constraint.holdsB`).

* **A built trace, position by position** (`getElem?_instances`, `stepB_eq`): every step of a
  trace that replays is of a rule of the registry (`rules_of_replayFromD`), so the trace's rule
  instances are its steps; and a step of a trace that replays fires in the state before it, which
  holds its premises (`premise_mem_stateAtD`).
* **Evaluation reads a pattern after the definitions** (`eval_valuation`, `evalT_eq_of_resFact`,
  `eval_eq_of_equated`): the valuation of a leaf is that of what its definitions resolve each
  metavariable to, so two patterns the check finds equal after the definitions, or equal as open
  terms over a structural carrier without destructors, have one value.  And a sort condition the
  check finds met holds (`condB_of_sortMet`), on a carrier whose constructors are structural,
  where normalization fixes names.
* **The positions** (`mem_layoutOrder`, `laidPos_inj`, `laidRealization_iv`): every class is laid
  out, two classes have two positions, and every slot of the leaf has its class's.
* **The constraints at a class** (`SolvedLaid`, the facts a solved leaf and its trace give,
  whose steps are of rules of the registry, whether or not the trace replays; `SolvedBuilt`, where
  it replays): the step at a class with a node is the step of its first node (`classStep`), one rule instance
  with every other of the class (`SolvedPre.evalInst`, the condition on classes and instances);
  so the leaf's nodes, premises and conclusions are the step's at their slot's time point
  (`SolvedLaid.holdsB_node`, `holdsB_premiseAt`, `holdsB_frPremise`, `holdsB_conclusionAt`),
  the step there logs the actions the class observes (`holdsB_action`; at a class without a node,
  the step the layout finds that logs them, `loggingStep`, `action_logged`), and its sort
  conditions hold (`holdsB_termCondition`); where the trace replays, its facts in a state are in
  the state there (`SolvedBuilt.holdsB_factInState`).  The facts the leaf records loosely, next to
  a node, are the node's (`LooseOfStep`, from the invariant of reached contexts): the solved check
  does not read them.  A step the registry has no rule for is one no replay fires, so on a trace
  that replays every class has the step it asks for (`rules_of_replayFromD`).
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
    (hT : registry.theory.constructorStructural = true) (hsh : Passes ShapeTest.scope read)
    {a b : Sig.GTermPattern} (ha : a.passes ShapeTest.scope = true)
    (hb : b.passes ShapeTest.scope = true)
    (h : equated registry (ctxDefs registry.theory read)
      ((ctxDefs registry.theory read).length + 1) a b = true) :
    a.eval (valuation registry read) = b.eval (valuation registry read) := by
  rw [eval_valuation, eval_valuation]
  simp only [equated, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · rw [h]
  · exact eval_eq_of_openEq hT
      (GTermPattern.constructorOnly_of_scope (hsh.resolveN registry.theory _ ha))
      (GTermPattern.constructorOnly_of_scope (hsh.resolveN registry.theory _ hb)) h _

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
  rw [classFailure_eq] at h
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


/-- **A step the check keeps for its class is a step of its view.** -/
theorem View.mem_steps_of_mem_distinctSteps {v : View Sig}
    {e : TimeMetaId × GLawfulProtocolRule Sig × Node Sig} (he : e ∈ v.distinctSteps) :
    ∃ r, (r, e.2.1, e.1, e.2.2) ∈ v.steps := by
  have key : ∀ (l : List (Nat × GLawfulProtocolRule Sig × TimeMetaId × Node Sig))
      (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig × Node Sig)),
      (∀ x ∈ l, x ∈ v.steps) → (∀ y ∈ acc, (y.1, y.2.2.1, y.2.1, y.2.2.2) ∈ v.steps) →
      ∀ y ∈ l.foldl (fun (acc : List (Nat × TimeMetaId × GLawfulProtocolRule Sig ×
          Node Sig)) x =>
        match x with
        | (r, R, s, n) => if acc.any (·.1 == r) then acc else acc ++ [(r, s, R, n)]) acc,
        (y.1, y.2.2.1, y.2.1, y.2.2.2) ∈ v.steps := by
    intro l
    induction l with
    | nil => exact fun _ _ h => h
    | cons x l ih =>
        intro acc hl hacc
        rw [List.foldl_cons]
        refine ih _ (fun x' hx' => hl x' (List.mem_cons_of_mem _ hx')) ?_
        obtain ⟨r, R, s, n⟩ := x
        dsimp only
        split
        · exact hacc
        · intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · exact hacc y hy
          · rw [List.mem_singleton] at hy
            subst hy
            exact hl _ List.mem_cons_self
  unfold View.distinctSteps at he
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
  exact ⟨y.1, key _ [] (fun _ h => h) nofun y hy⟩

end View

/-! ## The instances of a leaf's certificate -/

section Instances

/-- **A leaf's certificate has no instance of its own**: the instances are the leaf's nodes'
(`Certificate.withNodes`). -/
theorem certificate_nodes {registry : GRuleRegistry Sig}
    {l : OpenLeaf Sig} {cert : Certificate Sig}
    (h : certificate registry l = .ok cert) : cert.nodes = [] := by
  simp only [certificate, Except.ok.injEq] at h
  subst h
  rfl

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

/-- The instance of a node that passes the scope's tests passes them, at every position. -/
theorem inst_passes_of_node {t : TimeMetaId} {n : Checker.Node Sig}
    (h : n.passes ShapeTest.scope = true) (x : TermMetaId) :
    ((⟨t, n.rule, paramPatterns n.rule n.σ⟩ : Node Sig).inst x).passes ShapeTest.scope = true := by
  simp only [Node.inst, paramPatterns, List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hlt : x.val < metaCeil (n.rule.rule.params ++ n.rule.rule.metas)
  · simp only [List.getElem?_range hlt, Option.map_some, Option.getD_some]
    exact Node.σ_passes h _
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

/-! ## The positions of the layout

The layout gives every class of a leaf's slots a position of its own (`laidPos`), after the steps
in front, at the class's place in the order of the classes (`laidOrder`), which has every class
whatever the orderings (`mem_layoutOrder`); and the realization gives every slot of the leaf its
class's position (`laidRealization_iv`). -/

section Positions

/-- The depth-first visit extends the order it starts from. -/
theorem visit_prefix (E : List (Nat × Nat)) :
    ∀ (fuel r : Nat) (O : List Nat), O <+: visit E fuel r O
  | 0, _, _ => List.prefix_refl _
  | fuel + 1, r, O => by
      unfold visit
      split
      · exact List.prefix_refl _
      · dsimp only
        have hfold : ∀ (ps : List Nat) (O₀ : List Nat),
            O₀ <+: ps.foldl (fun order p => visit E fuel p order) O₀ := by
          intro ps
          induction ps with
          | nil => intro O₀; exact List.prefix_refl _
          | cons p ps ih => intro O₀; exact (visit_prefix E fuel p O₀).trans (ih _)
        split
        · exact hfold _ _
        · exact (hfold _ _).trans (List.prefix_append _ _)

/-- **The visit of a class lays it out**, given fuel. -/
theorem mem_visit (E : List (Nat × Nat)) (fuel r : Nat) (O : List Nat) :
    r ∈ visit E (fuel + 1) r O := by
  unfold visit
  split
  · rename_i h
    exact List.contains_iff_mem.mp h
  · dsimp only
    split
    · rename_i h
      exact List.contains_iff_mem.mp h
    · exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **Every class is laid out**, whatever the orderings: the depth-first order has every class it
starts from. -/
theorem mem_layoutOrder {reps : List Nat} {E : List (Nat × Nat)} {r : Nat} (hr : r ∈ reps) :
    r ∈ layoutOrder reps E := by
  unfold layoutOrder
  dsimp only
  have key : ∀ (rs : List Nat) (O : List Nat),
      (∀ x ∈ O, x ∈ rs.foldl (fun order r => visit E (reps.length + 1) r order) O) ∧
        ∀ x ∈ rs, x ∈ rs.foldl (fun order r => visit E (reps.length + 1) r order) O := by
    intro rs
    induction rs with
    | nil => intro O; exact ⟨fun x hx => hx, nofun⟩
    | cons q rs ih =>
        intro O
        obtain ⟨h1, h2⟩ := ih (visit E (reps.length + 1) q O)
        refine ⟨fun x hx => h1 x ((visit_prefix E _ q O).subset hx), fun x hx => ?_⟩
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h1 _ (mem_visit E _ _ O)
        · exact h2 x hx
  exact (key _ []).2 r (List.mem_append_right _ hr)

/-- **A slot a leaf names is one its expansion names**: a node's record has the node's rule at its
slot. -/
theorem slot_mem_readCtx_of_mem {X : Ctx Sig} {t : TimeMetaId}
    (ht : t ∈ X.flatMap Constraint.freeSlots) : t ∈ (readCtx X).flatMap Constraint.freeSlots := by
  obtain ⟨c, hc, htc⟩ := List.mem_flatMap.mp ht
  cases hn : c.isNode
  · exact List.mem_flatMap.mpr ⟨c, Ctx.mem_expand_of_mem hc hn, htc⟩
  · cases c with
    | node s n =>
        simp only [Constraint.freeSlots, Constraint.timeMetas, List.mem_singleton] at htc
        subst htc
        exact List.mem_flatMap.mpr ⟨_, ruleAt_mem_readCtx hc,
          by simp [Constraint.freeSlots, Constraint.timeMetas]⟩
    | _ => simp [Constraint.isNode] at hn

/-- **A slot a constraint of a leaf's expansion names is one the leaf names**: the record of a
node is at its slot, and the ordering of an edge or a chain is between its slots. -/
theorem freeSlot_mem_of_mem_readCtx {X : Ctx Sig} {c : Constraint Sig} (hc : c ∈ readCtx X)
    {t : TimeMetaId} (ht : t ∈ c.freeSlots) : t ∈ X.flatMap Constraint.freeSlots := by
  rcases Ctx.mem_expand hc with hc' | ⟨s, n, hn, hcn⟩ | ⟨s, k, u, l, he, rfl⟩
  · exact List.mem_flatMap.mpr ⟨c, hc', ht⟩
  · have hts : t = s := by
      have h' : t ∈ c.timeMetas := by
        cases c with
        | formula φ =>
            exfalso
            simp only [Node.record, List.mem_cons, reduceCtorEq, List.mem_append,
              List.mem_flatMap, List.mem_map, false_or] at hcn
            rcases hcn with ⟨F, -, hF⟩ | ⟨F, -, hF⟩
            · cases F <;> simp [Node.recordPremise] at hF
            · cases hF
        | _ => exact ht
      exact Node.record_timeMetas hcn h'
    subst hts
    exact List.mem_flatMap.mpr ⟨_, hn, by simp [Constraint.freeSlots, Constraint.timeMetas]⟩
  · simp only [Constraint.ltIdx, Constraint.freeSlots, NNFFormula.freeTimeMetas,
      FormulaAtom.toTrace, TraceFormula.timeMetas, List.mem_cons, List.not_mem_nil,
      or_false] at ht
    rcases he with he | he <;> rcases ht with rfl | rfl <;>
      exact List.mem_flatMap.mpr ⟨_, he, by simp [Constraint.freeSlots, Constraint.timeMetas]⟩

/-- **The class of every slot of a leaf is laid out.** -/
theorem rep_mem_laidOrder {X : Ctx Sig} {t : TimeMetaId}
    (ht : t ∈ X.flatMap Constraint.freeSlots) :
    classRep (slotClasses (readCtx X)) t.val ∈ laidOrder X := by
  unfold laidOrder
  refine mem_layoutOrder ?_
  unfold classReps
  rw [List.mem_mergeSort, List.mem_eraseDups]
  exact List.mem_map.mpr ⟨t, slot_mem_readCtx_of_mem ht, rfl⟩

variable {registry : GRuleRegistry Sig} {X : Ctx Sig} {cert : Certificate Sig}

/-- **The step at the position of a class is the class's step.** -/
theorem laidTrace_getElem? {r : Nat} (hr : r ∈ laidOrder X) :
    (laidTrace registry X cert)[laidPos registry X cert r]? =
      some (classStep registry X cert r) := by
  have h1 : laidTrace registry X cert =
      prefixSteps registry X cert ++ (laidOrder X).map (classStep registry X cert) := rfl
  rw [h1]
  unfold laidPos
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map,
    List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hr), List.getElem_idxOf]
  rfl

/-- The step at the position of a class, with its rule. -/
theorem stepRuleAt?_laidPos {r : Nat} (hr : r ∈ laidOrder X) :
    stepRuleAt? registry (laidTrace registry X cert) (laidPos registry X cert r) =
      registry.rules[(classStep registry X cert r).rule]?.map
        (·, classStep registry X cert r) := by
  simp [stepRuleAt?, laidTrace_getElem? hr]

/-- **Two classes have two positions.** -/
theorem laidPos_inj {a b : Nat} (ha : a ∈ laidOrder X) (hb : b ∈ laidOrder X)
    (h : laidPos registry X cert a = laidPos registry X cert b) : a = b := by
  unfold laidPos at h
  have hidx : (laidOrder X).idxOf a = (laidOrder X).idxOf b := by omega
  have ha' := List.getElem_idxOf (List.idxOf_lt_length_of_mem ha)
  have hb' := List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)
  simp only [hidx] at ha'
  exact ha'.symm.trans hb'

/-- **The realization's time point of a slot of the leaf** is the position of its class. -/
theorem laidRealization_iv {t : TimeMetaId} (ht : t ∈ X.flatMap Constraint.freeSlots) :
    (laidRealization registry X cert).iv t =
      laidPos registry X cert (classRep (slotClasses (readCtx X)) t.val) := by
  have hmem : (t, laidPos registry X cert (classRep (slotClasses (readCtx X)) t.val)) ∈
      (laidRealization registry X cert).times :=
    List.mem_map.mpr ⟨t, List.mem_eraseDups.mpr ht, rfl⟩
  unfold Realization.iv
  cases hf : (laidRealization registry X cert).times.find? (·.1 == t) with
  | none => exact absurd (List.find?_eq_none.mp hf _ hmem) (by simp)
  | some p =>
      have hp := List.mem_of_find?_eq_some hf
      have hpt : p.1 = t := by simpa using List.find?_some hf
      obtain ⟨t', -, rfl⟩ := List.mem_map.mp hp
      simp only at hpt
      subst hpt
      rfl

/-- **The realization has a time point for every slot of the leaf.** -/
theorem mem_laidRealization_times {t : TimeMetaId} (ht : t ∈ X.flatMap Constraint.freeSlots) :
    t ∈ (laidRealization registry X cert).times.map Prod.fst :=
  List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨t, List.mem_eraseDups.mpr ht, rfl⟩, rfl⟩

/-- **The realization's value of a metavariable of the leaf** is the valuation's. -/
theorem laidRealization_tv {m : TermMetaId} (hm : m ∈ X.flatMap Constraint.termMetas) :
    (laidRealization registry X cert).tv m = valuation registry (readCtx X) m := by
  have hmem : (m, valuation registry (readCtx X) m) ∈ (laidRealization registry X cert).terms :=
    List.mem_map.mpr ⟨m, List.mem_eraseDups.mpr hm, rfl⟩
  unfold Realization.tv
  cases hf : (laidRealization registry X cert).terms.find? (·.1 == m) with
  | none => exact absurd (List.find?_eq_none.mp hf _ hmem) (by simp)
  | some p =>
      have hp := List.mem_of_find?_eq_some hf
      have hpm : p.1 = m := by simpa using List.find?_some hf
      obtain ⟨m', -, rfl⟩ := List.mem_map.mp hp
      simp only at hpm
      subst hpm
      rfl

/-- **Two slots of one class have one time point.** -/
theorem laidRealization_iv_eq_of_classRep {a b : TimeMetaId}
    (ha : a ∈ X.flatMap Constraint.freeSlots) (hb : b ∈ X.flatMap Constraint.freeSlots)
    (h : classRep (slotClasses (readCtx X)) a.val = classRep (slotClasses (readCtx X)) b.val) :
    (laidRealization registry X cert).iv a = (laidRealization registry X cert).iv b := by
  rw [laidRealization_iv ha, laidRealization_iv hb, h]

/-- **Two slots of two classes have two time points.** -/
theorem laidRealization_iv_ne {a b : TimeMetaId}
    (ha : a ∈ X.flatMap Constraint.freeSlots) (hb : b ∈ X.flatMap Constraint.freeSlots)
    (h : classRep (slotClasses (readCtx X)) a.val ≠ classRep (slotClasses (readCtx X)) b.val) :
    (laidRealization registry X cert).iv a ≠ (laidRealization registry X cert).iv b := by
  rw [laidRealization_iv ha, laidRealization_iv hb]
  exact fun he => h (laidPos_inj (rep_mem_laidOrder ha) (rep_mem_laidOrder hb) he)

/-- **Two slots of the leaf have one time point exactly where they are one class.** -/
theorem laidRealization_iv_eq_iff {a b : TimeMetaId}
    (ha : a ∈ X.flatMap Constraint.freeSlots) (hb : b ∈ X.flatMap Constraint.freeSlots) :
    (laidRealization registry X cert).iv a = (laidRealization registry X cert).iv b ↔
      classRep (slotClasses (readCtx X)) a.val = classRep (slotClasses (readCtx X)) b.val :=
  ⟨fun he => Classical.byContradiction fun hne => laidRealization_iv_ne ha hb hne he,
    laidRealization_iv_eq_of_classRep ha hb⟩

end Positions

/-! ## The steps of the classes -/

section Steps

variable {registry : GRuleRegistry Sig}

/-- **A rule index the registry has is one of a rule `p` accepts** (`ruleIndex`): where `p`
accepts none, the index is past the registry's rules. -/
theorem ruleIndex_spec {p : GLawfulProtocolRule Sig → Bool} {R : GLawfulProtocolRule Sig}
    (h : registry.rules[ruleIndex registry p]? = some R) : p R = true := by
  unfold ruleIndex at h
  cases hf : registry.rules.findIdx? p with
  | none => simp [hf] at h
  | some i =>
      rw [hf, Option.getD_some] at h
      obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
      rw [List.getElem?_eq_getElem hlt] at h
      cases h
      exact hp

/-- **Every step of a witness that replays is of a rule of the registry.** -/
theorem rules_of_replayFromD :
    ∀ (s : StateD Sig) (w : List (StepD Sig)), (replayFromD registry s w).isSome = true →
      ∀ st ∈ w, (registry.rules[st.rule]?).isSome = true
  | _, [], _, _, h => absurd h List.not_mem_nil
  | s, st₀ :: w, hrep, st, hst => by
      simp only [replayFromD] at hrep
      split at hrep
      · simp at hrep
      · rename_i r₀ hr₀
        split at hrep
        · rename_i s' _
          rcases List.mem_cons.mp hst with rfl | hst
          · simp [hr₀]
          · exact rules_of_replayFromD s' w hrep st hst
        · simp at hrep

/-- **The first candidate that logs an action logs it**, where it is of a rule of the registry:
`noStep`, where none does, is of none. -/
theorem logsB_of_find?_getD {l : List (StepD Sig)} {a : GAction Sig}
    (h : (registry.rules[((l.find? (logsB registry · a)).getD (noStep registry)).rule]?).isSome =
      true) :
    logsB registry ((l.find? (logsB registry · a)).getD (noStep registry)) a = true := by
  cases hf : l.find? (logsB registry · a) with
  | none =>
      rw [hf] at h
      simp [noStep] at h
  | some st => simpa using List.find?_some hf

/-- **The step that `loggingStep` finds logs the action**, where it is of a rule of the
registry. -/
theorem logsB_loggingStep {copies : List (StepD Sig)} {taken : List Sig.GTerm} {a : GAction Sig}
    (h : (registry.rules[(loggingStep registry copies taken a).rule]?).isSome = true) :
    logsB registry (loggingStep registry copies taken a) a = true := by
  unfold loggingStep at h ⊢
  exact logsB_of_find?_getD h

/-- **The step of a class with a node** is the step of its first node. -/
theorem classStep_node {X : Ctx Sig} {cert : Certificate Sig} {r : Nat}
    {e : Nat × GLawfulProtocolRule Sig × TimeMetaId × Node Sig}
    (h : (leafView registry X cert).steps.find? (·.1 == r) = some e) :
    classStep registry X cert r =
      nodeStep registry (valuation registry (readCtx X)) e.2.1 e.2.2.2 := by
  obtain ⟨r₀, R₀, s₀, n₀⟩ := e
  unfold classStep classStepOf layoutData
  simp only [h]

/-- **The step of a class without a node that observes an action** logs it, if any step does
(`loggingStep`). -/
theorem classStep_action {X : Ctx Sig} {cert : Certificate Sig} {r : Nat}
    {A : GActionPattern Sig} (h : (leafView registry X cert).steps.find? (·.1 == r) = none)
    (hA : classAction? (readCtx X) (leafView registry X cert).cls r = some A) :
    classStep registry X cert r = loggingStep registry (nodeSteps registry X cert)
      (nodeNames registry X cert) (A.evalT registry.theory (valuation registry (readCtx X))) := by
  unfold classStep classStepOf layoutData
  simp only [h, hA, nodeSteps, nodeNames]

/-- **The step of a class with neither a node nor an observed action** is the dummy `fr`. -/
theorem classStep_dummy {X : Ctx Sig} {cert : Certificate Sig} {r : Nat}
    (h : (leafView registry X cert).steps.find? (·.1 == r) = none)
    (hA : classAction? (readCtx X) (leafView registry X cert).cls r = none) :
    classStep registry X cert r = dummyStep registry (dummyBase registry X) r := by
  unfold classStep classStepOf layoutData
  simp only [h, hA, dummyBase]

/-- **The first action a class observes** is the first the reader lists at a slot of it
(`loggedAt`). -/
theorem classAction?_rep (v : View Sig) (ctx : Ctx Sig) (t : TimeMetaId) :
    classAction? ctx v.cls (v.rep t) = (loggedAt v ctx t).head? := by
  unfold loggedAt
  rw [List.head?_filterMap]
  rfl

/-- **The dummy step's rule is `fr`**, where it is of a rule of the registry. -/
theorem dummyStep_rule {base r : Nat} {R : GLawfulProtocolRule Sig}
    (h : registry.rules[(dummyStep registry base r).rule]? = some R) :
    R = AttackerRules.fr Sig := by
  simpa using ruleIndex_spec h

end Steps

/-! ## The realization of a solved leaf, class by class -/

section Realization

variable {registry : GRuleRegistry Sig}

/-- **The facts the leaf records loosely are facts of the instances of its steps**, as the view `v`
of its expansion `ctx` reads them, after the definitions: a premise, a fresh name taken and a fact
in a state are a premise of the instance of a step of its slot's class, and a conclusion is a
conclusion of one.  At a leaf the search reaches that passes the condition on equations, they are
(`SolvedForm.looseOfStep_of_looseTied`, from the invariant's `LooseTied`). -/
structure LooseOfStep (v : View Sig) (ctx : Ctx Sig) : Prop where
  premiseAt : ∀ F s, Constraint.premiseAt F s ∈ ctx →
    ∃ x ∈ v.stepsAt s, (v.premises x.1 x.2).contains (v.resFact F) = true
  frPremise : ∀ t s, Constraint.frPremise t s ∈ ctx →
    ∃ x ∈ v.stepsAt s, (v.premises x.1 x.2).contains (v.resFact (.Fr t)) = true
  factInState : ∀ F s, Constraint.factInState F s ∈ ctx →
    ∃ x ∈ v.stepsAt s, (v.premises x.1 x.2).contains (v.resFact F) = true
  conclusionAt : ∀ F s, Constraint.conclusionAt F s ∈ ctx →
    ∃ x ∈ v.stepsAt s, (v.conclusions x.1 x.2).contains (v.resFact F) = true

/-- **A leaf the solved check accepts, with the trace read off its graph**, before the rules of its
steps: the certificate has no instance of its own (`certificate_nodes`), the carrier is
structural, the leaf passes the shape tests of the scope, its loose facts are its steps'
(`LooseOfStep`), it passes the conditions of the check that the realization reads (equations and
sorts, classes and instances, observed actions), and the closers do not close it on a cycle of
orderings or on a negated time equality inside one class.  What the steps of the classes without a
node read (`SolvedPre.stepless_action`, `SolvedPre.not_concluded`), from which the rules of all
the steps follow where the trace fails (`SolvedPre.rules_of`). -/
structure SolvedPre (registry : GRuleRegistry Sig) (X : Ctx Sig) (cert : Certificate Sig) :
    Prop where
  nodes : cert.nodes = []
  structural : registry.theory.constructorStructural = true
  shape : Passes ShapeTest.scope X
  noEquationFailure : equationFailure registry (leafView registry X cert) (readCtx X) = none
  noClassFailure : classFailure registry (leafView registry X cert) = none
  looseOfStep : LooseOfStep (leafView registry X cert) (readCtx X)
  noActionFailure : actionFailure registry (leafView registry X cert) (readCtx X) = none
  acyclic : cyclicOrder (readCtx X) = false
  noSlotEqClash : slotEqClash (readCtx X) = false

/-- **A leaf the solved check accepts, with the trace read off its graph, whose steps are of rules
of the registry** (`SolvedPre`, and every step of the trace is of a rule of the registry).  What
the realization of its steps reads (`SolvedLaid.stepOf`, `SolvedLaid.premise`, …), which does not
need the trace to replay. -/
structure SolvedLaid (registry : GRuleRegistry Sig) (X : Ctx Sig) (cert : Certificate Sig) :
    Prop extends SolvedPre registry X cert where
  rules : ∀ st ∈ laidTrace registry X cert, (registry.rules[st.rule]?).isSome = true

/-- **A leaf the solved check accepts, with the trace read off its graph** (`SolvedLaid`), whose
trace replays (the check's last condition), and keeps its statements that no step lies between
two slots (a leaf of the scope has none, `Search.Invariant.noAdjacency`). -/
structure SolvedBuilt (registry : GRuleRegistry Sig) (X : Ctx Sig) (cert : Certificate Sig) :
    Prop extends SolvedLaid registry X cert where
  replays : (replayD registry (laidTrace registry X cert)).isSome = true
  adjacent : ∀ e ∈ adjEdges (readCtx X),
    (laidRealization registry X cert).iv e.2 ≤ (laidRealization registry X cert).iv e.1 + 1

variable {X : Ctx Sig} {cert : Certificate Sig}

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

namespace SolvedPre

variable (h : SolvedPre registry X cert)
include h

/-- An instance of the certificate is a node of the leaf. -/
theorem node_of_mem {a : Node Sig} (ha : a ∈ (cert.withNodes X).nodes) :
    ∃ n, Constraint.node a.slot n ∈ X ∧ a = ⟨a.slot, n.rule, paramPatterns n.rule n.σ⟩ :=
  withNodes_node h.nodes ha

/-- The instance of a node of the certificate passes the scope's tests, at every position. -/
theorem inst_passes {a : Node Sig} (ha : a ∈ (cert.withNodes X).nodes) (x : TermMetaId) :
    (a.inst x).passes ShapeTest.scope = true := by
  obtain ⟨n, hn, ha'⟩ := h.node_of_mem ha
  rw [ha']
  exact inst_passes_of_node (h.shape _ hn) x

/-- **Two instances the check reads in one class have one rule, and parameters of one value**
under the construction's valuation (the condition on classes and instances). -/
theorem evalInst {e₁ e₂ : Nat × GLawfulProtocolRule Sig × TimeMetaId × Node Sig}
    (h₁ : e₁ ∈ (leafView registry X cert).steps) (h₂ : e₂ ∈ (leafView registry X cert).steps)
    (hr : e₁.1 = e₂.1) :
    e₁.2.1 = e₂.2.1 ∧ ∀ x ∈ e₁.2.1.rule.params,
      (e₁.2.2.2.inst x).eval (valuation registry (readCtx X)) =
        (e₂.2.2.2.inst x).eval (valuation registry (readCtx X)) := by
  obtain ⟨hR, hs⟩ := sameInstance_of_classFailure h.noClassFailure h₁ h₂ hr
  have hc₁ := h.inst_passes (View.mem_nodes_of_mem_steps h₁).1
  have hc₂ := h.inst_passes (View.mem_nodes_of_mem_steps h₂).1
  refine ⟨hR, fun x hx => ?_⟩
  rcases hs with hs | hs
  · simp only [sameInstance, List.all_eq_true] at hs
    exact eval_eq_of_equated h.structural h.shape.expand (hc₁ x) (hc₂ x) (hs x hx)
  · simp only [sameInstance, List.all_eq_true] at hs
    exact (eval_eq_of_equated h.structural h.shape.expand (hc₂ x) (hc₁ x)
      (hs x (hR ▸ hx))).symm

end SolvedPre

namespace SolvedLaid

variable (h : SolvedLaid registry X cert)
include h

/-- **The step at the position of a laid-out class** is the class's, of a rule of the registry. -/
theorem stepAt {r : Nat} (hr : r ∈ laidOrder X) :
    ∃ R, registry.rules[(classStep registry X cert r).rule]? = some R ∧
      stepRuleAt? registry (laidTrace registry X cert) (laidPos registry X cert r) =
        some (R, classStep registry X cert r) := by
  have hmem : classStep registry X cert r ∈ laidTrace registry X cert :=
    List.mem_of_getElem? (laidTrace_getElem? hr)
  obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (h.rules _ hmem)
  exact ⟨R, hR, by rw [stepRuleAt?_laidPos hr, hR]; rfl⟩

omit h in
/-- **The step of the node of an instance of the certificate**: at a parameter of the node's rule,
its value is the instance's pattern there under the valuation. -/
theorem nodeStep_valuation {tv : Sig.TermValuation} {R : GLawfulProtocolRule Sig} {a : Node Sig}
    {n : Checker.Node Sig} (ha : a = ⟨a.slot, n.rule, paramPatterns n.rule n.σ⟩)
    {x : TermMetaId} (hx : x ∈ n.rule.rule.params) :
    (nodeStep registry tv R a).valuation x = (a.inst x).eval tv := by
  rw [ha]
  unfold nodeStep
  rw [valuation_of_paramPatterns hx, inst_of_paramPatterns hx]

/-- **The step at the time point of a slot where the check reads an instance**: of the instance's
rule, and its values agree with the instance's at the rule's parameters, up to the normalizer.  The
class's step is the step of its first node (`classStep`), one rule instance with every other of
the class (the condition on classes and instances). -/
theorem stepOf {t : TimeMetaId} (ht : t ∈ X.flatMap Constraint.freeSlots)
    {R : GLawfulProtocolRule Sig} {a : Node Sig}
    (hst : (R, a) ∈ (leafView registry X cert).stepsAt t) :
    ∃ st, stepRuleAt? registry (laidTrace registry X cert)
        ((laidRealization registry X cert).iv t) = some (R, st) ∧
      ∀ x ∈ R.rule.params, registry.theory.normTerm
        ((a.inst x).eval (valuation registry (readCtx X))) =
          registry.theory.normTerm (st.valuation x) := by
  -- the entry of the view
  obtain ⟨e, he, hee⟩ := List.mem_filterMap.mp hst
  obtain ⟨r, R', t', a'⟩ := e
  have hrt : r = classRep (slotClasses (readCtx X)) t.val ∧ R = R' ∧ a = a' := by
    simp only at hee
    split at hee
    · rename_i hrt
      simp only [Option.some.injEq, Prod.mk.injEq] at hee
      exact ⟨by simpa [View.rep, View.of] using hrt, hee.1.symm, hee.2.symm⟩
    · cases hee
  obtain ⟨hr, rfl, rfl⟩ := hrt
  -- the class's first step
  obtain ⟨e₀, he₀⟩ : ∃ e₀, (leafView registry X cert).steps.find? (·.1 == r) = some e₀ := by
    cases hf : (leafView registry X cert).steps.find? (·.1 == r) with
    | none => exact absurd (List.find?_eq_none.mp hf _ he) (by simp)
    | some e₀ => exact ⟨e₀, rfl⟩
  have he₀m := List.mem_of_find?_eq_some he₀
  have he₀r : e₀.1 = r := by simpa using List.find?_some he₀
  obtain ⟨hRe, hinst⟩ := h.evalInst he he₀m he₀r.symm
  obtain ⟨r₀, R₀, s₀, n₀⟩ := e₀
  simp only at he₀r hRe hinst
  subst hRe
  have hcs : classStep registry X cert r =
      nodeStep registry (valuation registry (readCtx X)) R n₀ := classStep_node he₀
  have hmem : r ∈ laidOrder X := by
    rw [hr]
    exact rep_mem_laidOrder ht
  obtain ⟨R', hR', hst'⟩ := h.stepAt hmem
  rw [hcs] at hR' hst'
  have hRR : R = R' := (by simpa using ruleIndex_spec hR' : R' = R).symm
  subst hRR
  refine ⟨_, by rw [laidRealization_iv ht, ← hr]; exact hst', fun x hx => ?_⟩
  -- the step's values are the first node's instance's
  obtain ⟨hn₀, hR₀, -, -⟩ := View.mem_nodes_of_mem_steps he₀m
  simp only at hn₀ hR₀
  obtain ⟨m, -, hm⟩ := h.node_of_mem hn₀
  have hmr : R = m.rule := hR₀.trans (congrArg Node.rule hm)
  rw [hinst x hx, nodeStep_valuation hm (hmr ▸ hx)]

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
theorem premise {t : TimeMetaId} (ht : t ∈ X.flatMap Constraint.freeSlots)
    {R : GLawfulProtocolRule Sig} {a : Node Sig}
    (hst : (R, a) ∈ (leafView registry X cert).stepsAt t) {F : GFactPattern Sig}
    (hF : ((leafView registry X cert).premises R a).contains
      ((leafView registry X cert).resFact F) = true) :
    ∃ st, stepRuleAt? registry (laidTrace registry X cert)
        ((laidRealization registry X cert).iv t) = some (R, st) ∧
      F.evalT registry.theory (valuation registry (readCtx X)) ∈
        premisesOf registry.theory R st.valuation := by
  obtain ⟨st, hst', hagree⟩ := h.stepOf ht hst
  obtain ⟨P, hP, hPF⟩ := List.mem_map.mp (List.contains_iff_mem.mp hF)
  refine ⟨st, hst', ?_⟩
  rw [evalT_of_resFact (fun x hx => Checker.Node.mem_params_of_premise (n := ⟨R, []⟩) hP x hx)
    hagree hPF]
  exact List.mem_map.mpr ⟨P, hP, rfl⟩

/-- **A conclusion the check reads at an instance of a slot's class is a conclusion of the step
at its time point.** -/
theorem conclusion {t : TimeMetaId} (ht : t ∈ X.flatMap Constraint.freeSlots)
    {R : GLawfulProtocolRule Sig} {a : Node Sig}
    (hst : (R, a) ∈ (leafView registry X cert).stepsAt t) {F : GFactPattern Sig}
    (hF : ((leafView registry X cert).conclusions R a).contains
      ((leafView registry X cert).resFact F) = true) :
    ∃ st, stepRuleAt? registry (laidTrace registry X cert)
        ((laidRealization registry X cert).iv t) = some (R, st) ∧
      F.evalT registry.theory (valuation registry (readCtx X)) ∈
        conclusionsOf registry.theory R st.valuation := by
  obtain ⟨st, hst', hagree⟩ := h.stepOf ht hst
  obtain ⟨P, hP, hPF⟩ := List.mem_map.mp (List.contains_iff_mem.mp hF)
  refine ⟨st, hst', ?_⟩
  rw [evalT_of_resFact
    (fun x hx => Checker.Node.mem_params_of_conclusion (n := ⟨R, []⟩) hP x hx) hagree hPF]
  exact List.mem_map.mpr ⟨P, hP, rfl⟩

/-- **An action an instance of a slot's class logs, as the check reads it** (`logsAction`), is
logged by the step at the slot's time point. -/
theorem action {t : TimeMetaId} (ht : t ∈ X.flatMap Constraint.freeSlots)
    {R : GLawfulProtocolRule Sig} {a : Node Sig}
    (hst : (R, a) ∈ (leafView registry X cert).stepsAt t) {A : GActionPattern Sig}
    (hA : A.passes ShapeTest.scope = true)
    (hlog : logsAction registry (leafView registry X cert) R a A = true) :
    ∃ st, stepRuleAt? registry (laidTrace registry X cert)
        ((laidRealization registry X cert).iv t) = some (R, st) ∧
      A.evalT registry.theory (valuation registry (readCtx X)) ∈
        (stepView registry.theory R st).label := by
  obtain ⟨st, hst', hagree⟩ := h.stepOf ht hst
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
  have hrc : R.rule.passes ShapeTest.scope = true := by
    rw [hmr]; exact (Node.passes_iff.mp (h.shape _ hmX)).1
  have hsub : SubstPasses ShapeTest.scope a.inst := fun x => h.inst_passes ha x
  simp only [logsAction, List.any_eq_true] at hlog
  obtain ⟨P, hP, hPA⟩ := hlog
  split at hPA
  · rename_i eqs heqs
    have hPc : (P.subst a.inst).passes ShapeTest.scope = true :=
      GActionPattern.passes_subst hsub P ((GProtocolRule.passes_iff.mp hrc).2.1 P hP)
    have hc := actionArgEquations_passes heqs hPc hA
    have hev : (P.subst a.inst).eval (valuation registry (readCtx X)) =
        A.eval (valuation registry (readCtx X)) :=
      eval_eq_of_actionArgEquations heqs fun e he =>
        eval_eq_of_equated h.structural h.shape.expand (hc e he).1 (hc e he).2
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

/-- **A node of the leaf is the step at its slot's time point**: its rule, with its instance's
values at the rule's parameters, up to the normalizer. -/
theorem holdsB_node {t : TimeMetaId} {n : Checker.Node Sig} (hc : Constraint.node t n ∈ X)
    {tv : Sig.TermValuation}
    (htv : ∀ m ∈ n.metas, tv m = valuation registry (readCtx X) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.node t n).holdsB registry (laidTrace registry X cert) tv
      (laidRealization registry X cert).iv π = true := by
  have he := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
    (mem_withNodes_of_node (cert := cert) hc)
  have hst : (n.rule, (⟨t, n.rule, paramPatterns n.rule n.σ⟩ : Node Sig)) ∈
      (leafView registry X cert).stepsAt t :=
    List.mem_filterMap.mpr ⟨_, he, by simp [View.rep, View.of]⟩
  obtain ⟨st, hst', hagree⟩ := h.stepOf (List.mem_flatMap.mpr ⟨_, hc, by
    simp [Constraint.freeSlots, Constraint.timeMetas]⟩) hst
  simp only [Constraint.holdsB]
  rw [stepB_eq h.rules hst']
  simp only [decide_true, Bool.true_and, List.all_eq_true, decide_eq_true_eq]
  intro x hx
  rw [← hagree x hx, inst_of_paramPatterns hx,
    GTermPattern.eval_congr (n.σ x) fun m hm => htv m (Checker.Node.mem_metas_of_param hx hm)]

/-- **A premise the leaf records at a slot is a premise of the step at its time point.** -/
theorem holdsB_premiseAt {F : GFactPattern Sig} {t : TimeMetaId}
    (hc : Constraint.premiseAt F t ∈ X) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ F.metas, tv m = valuation registry (readCtx X) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.premiseAt F t).holdsB registry (laidTrace registry X cert) tv
      (laidRealization registry X cert).iv π = true := by
  obtain ⟨⟨R, a⟩, hst, hF⟩ := h.looseOfStep.premiseAt F t (Ctx.mem_expand_of_mem hc rfl)
  obtain ⟨st, hst', hmem⟩ := h.premise (List.mem_flatMap.mpr ⟨_, hc, by
    simp [Constraint.freeSlots, Constraint.timeMetas]⟩) hst hF
  simp only [Constraint.holdsB]
  rw [stepB_eq h.rules hst', GFactPattern.evalT_congr registry.theory F htv]
  exact List.contains_iff_mem.mpr hmem

/-- **A fresh-name premise the leaf records at a slot is a premise of the step at its time
point.** -/
theorem holdsB_frPremise {u : Sig.GTermPattern} {t : TimeMetaId}
    (hc : Constraint.frPremise u t ∈ X) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ u.metas, tv m = valuation registry (readCtx X) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.frPremise u t).holdsB registry (laidTrace registry X cert) tv
      (laidRealization registry X cert).iv π = true := by
  obtain ⟨⟨R, a⟩, hst, hF⟩ := h.looseOfStep.frPremise u t (Ctx.mem_expand_of_mem hc rfl)
  obtain ⟨st, hst', hmem⟩ := h.premise (List.mem_flatMap.mpr ⟨_, hc, by
    simp [Constraint.freeSlots, Constraint.timeMetas]⟩) hst hF
  simp only [Constraint.holdsB]
  rw [stepB_eq h.rules hst', GFactPattern.evalT_congr registry.theory (.Fr u) htv]
  exact List.contains_iff_mem.mpr hmem

/-- **A slot of a class with no node of the leaf has no instance the check reads**: the check's
steps are the leaf's nodes (`SolvedLaid.node_of_mem`). -/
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

/-- **A conclusion the leaf records at a slot is a conclusion of the step at its time point**: of
an instance of the class (`LooseOfStep`). -/
theorem holdsB_conclusionAt {F : GFactPattern Sig} {t : TimeMetaId}
    (hc : Constraint.conclusionAt F t ∈ X) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ F.metas, tv m = valuation registry (readCtx X) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.conclusionAt F t).holdsB registry (laidTrace registry X cert) tv
      (laidRealization registry X cert).iv π = true := by
  have hcr : Constraint.conclusionAt F t ∈ readCtx X := Ctx.mem_expand_of_mem hc rfl
  obtain ⟨⟨R, a⟩, hst, hF⟩ := h.looseOfStep.conclusionAt F t hcr
  obtain ⟨st, hst', hmem⟩ := h.conclusion (List.mem_flatMap.mpr ⟨_, hc, by
    simp [Constraint.freeSlots, Constraint.timeMetas]⟩) hst hF
  simp only [Constraint.holdsB]
  rw [stepB_eq h.rules hst', GFactPattern.evalT_congr registry.theory F htv]
  exact List.contains_iff_mem.mpr hmem

/-- **A sort condition of the leaf holds under the realization's values**, on a carrier whose
constructors are structural (the condition on equations and sorts). -/
theorem holdsB_termCondition {c : GTermCondition Sig.toGTermSignature}
    (hc : Constraint.termCondition c ∈ X) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ c.metas, tv m = valuation registry (readCtx X) m)
    (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.termCondition c).holdsB registry (laidTrace registry X cert) tv iv π = true := by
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

/-- **The observed actions at a slot of a class without a step are one `KU` after the
definitions** (the condition on observed actions): an action the leaf observes at a slot whose
class has no instance is a `KU`, and every action observed in the class is it after the
definitions. -/
theorem stepless_logged {A : GActionPattern Sig} {t : TimeMetaId}
    (hcr : Constraint.formula (.atom true (.action A t)) ∈ readCtx X)
    (hsa : (leafView registry X cert).stepAt t = none) :
    ∀ B ∈ loggedAt (leafView registry X cert) (readCtx X) t,
      (leafView registry X cert).resAct B = (leafView registry X cert).resAct A := by
  have hA := h.noActionFailure
  rw [actionFailure_eq, Option.map_eq_none_iff] at hA
  have := List.findSome?_eq_none_iff.mp hA _ hcr
  simp only [hsa] at this
  intro B hB
  split at this
  · split at this
    · rename_i hall
      exact beq_iff_eq.mp (List.all_eq_true.mp hall B hB)
    · cases this
  · cases this

/-- **An action the leaf observes at a slot is logged by the step at its time point**: an instance
of the class logs it (the condition on observed actions), or, for a class without a step, the step
the layout gives the class logs the first action the class observes (`loggingStep`), which is the
action after the definitions. -/
theorem action_logged {A : GActionPattern Sig} {t : TimeMetaId}
    (hc : Constraint.formula (.atom true (.action A t)) ∈ X) :
    ∃ R st, stepRuleAt? registry (laidTrace registry X cert)
      ((laidRealization registry X cert).iv t) = some (R, st) ∧
      A.evalT registry.theory (valuation registry (readCtx X)) ∈
        (stepView registry.theory R st).label := by
  have hcr : Constraint.formula (.atom true (.action A t)) ∈ readCtx X :=
    Ctx.mem_expand_of_mem hc rfl
  have ht : t ∈ X.flatMap Constraint.freeSlots := List.mem_flatMap.mpr ⟨_, hc, by
    simp [Constraint.freeSlots, NNFFormula.freeTimeMetas, FormulaAtom.toTrace,
      TraceFormula.timeMetas]⟩
  cases hsa : (leafView registry X cert).stepAt t with
  | some p =>
      have hA := h.noActionFailure
      rw [actionFailure_eq] at hA
      rw [Option.map_eq_none_iff] at hA
      have := List.findSome?_eq_none_iff.mp hA _ hcr
      simp only [hsa] at this
      split at this
      · rename_i hany
        obtain ⟨⟨R, a⟩, hm, hlg⟩ := List.any_eq_true.mp hany
        obtain ⟨st, hst', hmem⟩ := h.action ht hm (h.shape _ hc) hlg
        exact ⟨R, st, hst', hmem⟩
      · cases this
  | none =>
      -- a class without a step: the step the layout gives it logs the class's first action
      have hr := rep_mem_laidOrder ht
      obtain ⟨R, hR, hst⟩ := h.stepAt hr
      refine ⟨R, _, by rw [laidRealization_iv ht]; exact hst, ?_⟩
      have hrep : (leafView registry X cert).rep t = classRep (slotClasses (readCtx X)) t.val :=
        rfl
      have hfind : (leafView registry X cert).steps.find?
          (·.1 == classRep (slotClasses (readCtx X)) t.val) = none := by
        simp only [View.stepAt, Option.map_eq_none_iff] at hsa
        rw [← hrep]
        exact hsa
      -- the class observes an action: the first is one with `A` after the definitions
      have hlogA : A ∈ loggedAt (leafView registry X cert) (readCtx X) t :=
        List.mem_filterMap.mpr ⟨_, hcr, by simp⟩
      obtain ⟨B, hB⟩ : ∃ B, (loggedAt (leafView registry X cert) (readCtx X) t).head? = some B := by
        cases hl : loggedAt (leafView registry X cert) (readCtx X) t with
        | nil => rw [hl] at hlogA; cases hlogA
        | cons B _ => exact ⟨B, rfl⟩
      have hBl : B ∈ loggedAt (leafView registry X cert) (readCtx X) t :=
        List.mem_of_head? hB
      have hcs : classStep registry X cert (classRep (slotClasses (readCtx X)) t.val) =
          loggingStep registry (nodeSteps registry X cert) (nodeNames registry X cert)
            (B.evalT registry.theory (valuation registry (readCtx X))) := by
        have hact : classAction? (readCtx X) (leafView registry X cert).cls
            (classRep (slotClasses (readCtx X)) t.val) = some B := by
          rw [← hrep, classAction?_rep]
          exact hB
        exact classStep_action hfind hact
      rw [hcs] at hR ⊢
      have hlogs := logsB_loggingStep (Option.isSome_iff_exists.mpr ⟨_, hR⟩)
      unfold logsB at hlogs
      rw [hR] at hlogs
      -- `B` is one with `A` after the definitions
      have hBA := h.stepless_logged hcr hsa B hBl
      have hev : B.evalT registry.theory (valuation registry (readCtx X)) =
          A.evalT registry.theory (valuation registry (readCtx X)) := by
        unfold GActionPattern.evalT
        rw [act_eval_valuation, act_eval_valuation]
        exact congrArg
          (fun C => registry.theory.normAction (C.eval (openNames registry (readCtx X)))) hBA
      rw [← hev]
      exact List.contains_iff_mem.mp hlogs

/-- **An observed action of the leaf holds on the trace at its slot's time point**: the step there
logs it (`action_logged`). -/
theorem holdsB_action {A : GActionPattern Sig} {t : TimeMetaId}
    (hc : Constraint.formula (.atom true (.action A t)) ∈ X) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ A.metas, tv m = valuation registry (readCtx X) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.formula (.atom true (.action A t))).holdsB registry (laidTrace registry X cert)
      tv (laidRealization registry X cert).iv π = true := by
  obtain ⟨R, st, hst, hmem⟩ := h.action_logged hc
  have hL : (labelsD registry (laidTrace registry X cert))[
      (laidRealization registry X cert).iv t]? = some (stepView registry.theory R st).label := by
    simp [labelsD, List.getElem?_map, getElem?_instances h.rules, hst, stepView]
  simp only [Constraint.holdsB, formulaB, adjacentSlots?, TraceEval.evalG, TraceEval.atomB,
    ite_true, hL]
  rw [GActionPattern.evalT_congr registry.theory A htv, List.contains_iff_mem.mpr hmem]

/-- **The step at the time point of a node's slot is the node's rule**, with values that agree
with the node's instance at the rule's parameters, up to the normalizer. -/
theorem stepOfNode {t : TimeMetaId} {n : Checker.Node Sig} (hc : Constraint.node t n ∈ X) :
    ∃ st, stepRuleAt? registry (laidTrace registry X cert)
        ((laidRealization registry X cert).iv t) = some (n.rule, st) ∧
      ∀ x ∈ n.rule.rule.params, registry.theory.normTerm (st.valuation x) =
        registry.theory.normTerm ((n.σ x).eval (valuation registry (readCtx X))) := by
  have he := View.mem_steps_of_mem_nodes (registry := registry) (ctx := readCtx X)
    (mem_withNodes_of_node (cert := cert) hc)
  have hst : (n.rule, (⟨t, n.rule, paramPatterns n.rule n.σ⟩ : Node Sig)) ∈
      (leafView registry X cert).stepsAt t :=
    List.mem_filterMap.mpr ⟨_, he, by simp [View.rep, View.of]⟩
  obtain ⟨st, hst', hagree⟩ := h.stepOf (List.mem_flatMap.mpr ⟨_, hc, by
    simp [Constraint.freeSlots, Constraint.timeMetas]⟩) hst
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
    (he : Constraint.edge s₁ k t₁ l ∈ X) :
    (stepB registry (laidTrace registry X cert) ((laidRealization registry X cert).iv s₁)
      fun r ρ => stepB registry (laidTrace registry X cert)
        ((laidRealization registry X cert).iv t₁) fun r' ρ' =>
      match (conclusionsOf registry.theory r ρ)[k]?, (premisesOf registry.theory r' ρ')[l]? with
      | some f, some g => decide (f = g)
      | _, _ => false) = true := by
  obtain ⟨n, n', F, G, hn, hn', hF, hG, hFG⟩ :=
    edgesJoin_of_edgesUnified (cert := cert.withNodes X) h.structural h.shape
      h.noEquationFailure hu s₁ k t₁ l he
  obtain ⟨st, hst, hag⟩ := h.stepOfNode hn
  obtain ⟨st', hst', hag'⟩ := h.stepOfNode hn'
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

end SolvedLaid

namespace SolvedBuilt

variable (h : SolvedBuilt registry X cert)
include h

/-- **A fact the leaf places in a state at a slot is in the state at its time point**: it is a
premise of the step there (`LooseOfStep`), which fires in the state before it. -/
theorem holdsB_factInState {F : GFactPattern Sig} {t : TimeMetaId}
    (hc : Constraint.factInState F t ∈ X) {tv : Sig.TermValuation}
    (htv : ∀ m ∈ F.metas, tv m = valuation registry (readCtx X) m)
    (π : Nat → Nat → Option (Nat × Nat)) :
    (Constraint.factInState F t).holdsB registry (laidTrace registry X cert) tv
      (laidRealization registry X cert).iv π = true := by
  obtain ⟨⟨R, a⟩, hst, hF⟩ := h.looseOfStep.factInState F t (Ctx.mem_expand_of_mem hc rfl)
  obtain ⟨st, hst', hmem⟩ := h.premise (List.mem_flatMap.mpr ⟨_, hc, by
    simp [Constraint.freeSlots, Constraint.timeMetas]⟩) hst hF
  obtain ⟨S₀, hS₀⟩ := Option.isSome_iff_exists.mp h.replays
  obtain ⟨S, hS, hin⟩ := premise_mem_stateAtD hS₀ hst' hmem
  simp only [Constraint.holdsB, hS]
  rw [GFactPattern.evalT_congr registry.theory F htv]
  exact hin

end SolvedBuilt

end Realization

end Tamalean.Core.Refutation.SolvedForm
