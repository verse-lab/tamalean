import Tamalean.Core.Search.GraphProgress
import Tamalean.Core.Search.Invariant.ConsumptionsTied

/-!
# A constraint at a step that none of its class's instances has

The condition of the solved check on the steps' instances (`SolvedForm.instanceFailure`)
reports a premise, a fresh name taken, a conclusion or a fact in a state of the leaf when no
instance of a step of its slot's class has it after the leaf's definitions.  Such a constraint
is one of the leaf itself, not of a node's record (`SolvedForm.mem_of_notOfStep`).  This module
shows that the check reports no constraint that is a fact of a node at its slot (`OfNodeAt`), at
a leaf that writes names only as concrete terms (`Ctx.namesOnlyB`)
(`SolvedForm.leafFailure_ne_notOfStep_of_ofNodeAt`).  By the invariant of reached contexts,
every premise and every fresh name taken that a leaf records loosely is such a fact
(`Search.ConsumptionsTied`).  So the check reports at most a fact in a state or a conclusion
that no node at its slot has, and a fact in a state only at a slot in the class of a node's slot
(`SolvedForm.notOfStepUnanswered_of_leafFailure`).  In the leaves the search reaches without a
source table, such a fact is at a slot where the leaf observes a sending (`K`)
(`Search.notOfStepLeft_of_leafFailure`, in `QuietSlots.lean`).

**Values and patterns.**  The invariant ties a premise to its node under every solution of the
equations, so at a leaf that passes the condition on equations the two have one value after the
definitions, under every valuation (`SolvedForm.unifies_resolve`).  The check compares them as
patterns (`List.contains`).  Two patterns with one value under every valuation are one pattern
when every concrete term of both is a name (`GTermPattern.eq_of_eval_eq`).  A pattern that
writes a compound ground term as one concrete term, `.concrete (pair(a, b))` for
`pair(.concrete a, .concrete b)`, has the value of another pattern.  No model of the frontend
writes one: its concrete terms are public names.
-/
namespace Tamalean.Core

/-! ## Patterns whose concrete terms are names -/

/-- The term is a name: a fresh name or a public name. -/
def GTerm.isName {TSig : GTermSignature} : GTerm TSig → Bool
  | .fresh _ | .const _ => true
  | .func _ _ => false

namespace GTermPattern

variable {TSig : GTermSignature}

mutual

/-- **Every concrete term of the pattern is a name** (`GTerm.isName`): the pattern writes no
compound ground term as one concrete term. -/
def namesOnly : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete t => t.isName
  | .func _ args => namesOnlyList args

/-- `namesOnly` of every pattern of the list. -/
def namesOnlyList : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => namesOnly p && namesOnlyList ps

end

@[simp] theorem namesOnlyList_eq (ps : List (GTermPattern TSig)) :
    namesOnlyList ps = ps.all namesOnly := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [namesOnlyList, ih]

@[simp] theorem namesOnly_metaVar (m : TermMetaId) :
    (metaVar (TSig := TSig) m).namesOnly = true := rfl

@[simp] theorem namesOnly_concrete (t : GTerm TSig) : (concrete t).namesOnly = t.isName := rfl

@[simp] theorem namesOnly_func (f : TSig.FunSym) (args : List (GTermPattern TSig)) :
    (func f args).namesOnly = args.all namesOnly := by
  simp [namesOnly]

/-- **A substitution by patterns whose concrete terms are names keeps a pattern so.** -/
theorem namesOnly_subst {σ : TermMetaId → GTermPattern TSig} (hσ : ∀ m, (σ m).namesOnly = true) :
    ∀ p : GTermPattern TSig, p.namesOnly = true → (p.subst σ).namesOnly = true := by
  intro p
  induction p using inductionOn with
  | metaVar m => intro _; exact hσ m
  | concrete t => intro h; exact h
  | func f args ih =>
      intro h
      simp only [subst_func, namesOnly_func, List.all_eq_true, List.mem_map] at h ⊢
      rintro _ ⟨q, hq, rfl⟩
      exact ih q hq (h q hq)

/-- A name and a valuation's value of a metavariable differ for some valuation. -/
theorem exists_eval_ne_concrete (m : TermMetaId) (t : GTerm TSig) :
    ∃ θ : TermValuation TSig, (metaVar m).eval θ ≠ (concrete t).eval θ := by
  by_cases ht : t = .fresh 0
  · exact ⟨fun _ => .fresh 1, by simp [ht]⟩
  · exact ⟨fun _ => .fresh 0, by simpa using fun h => ht h.symm⟩

/-- **Two patterns whose concrete terms are names, with one value under every valuation, are one
pattern.**  A metavariable has a value of each valuation's choice, so it is no other
metavariable, no name and no application; a name is no application; and two applications are of
one symbol, with arguments of one value each. -/
theorem eq_of_eval_eq : ∀ p q : GTermPattern TSig, p.namesOnly = true → q.namesOnly = true →
    (∀ θ, p.eval θ = q.eval θ) → p = q := by
  intro p
  induction p using inductionOn with
  | metaVar m =>
      intro q _ _ h
      cases q with
      | metaVar m' =>
          by_contra hne
          have := h fun x => if x = m then .fresh 0 else .fresh 1
          have hne' : m' ≠ m := fun e => hne (e ▸ rfl)
          simp [hne'] at this
      | concrete t =>
          obtain ⟨θ, hθ⟩ := exists_eval_ne_concrete m t
          exact absurd (h θ) hθ
      | func g bs =>
          have := h fun _ => .fresh 0
          simp at this
  | concrete t =>
      intro q hp _ h
      cases q with
      | metaVar m' =>
          obtain ⟨θ, hθ⟩ := exists_eval_ne_concrete m' t
          exact absurd (h θ).symm hθ
      | concrete t' =>
          have := h fun _ => .fresh 0
          simp only [eval_concrete] at this
          rw [this]
      | func g bs =>
          have := h fun _ => .fresh 0
          simp only [eval_concrete, eval_func] at this
          subst this
          simp [GTerm.isName] at hp
  | func f args ih =>
      intro q hp hq h
      cases q with
      | metaVar m' =>
          have := h fun _ => .fresh 0
          simp at this
      | concrete t' =>
          have := h fun _ => .fresh 0
          simp only [eval_concrete, eval_func] at this
          subst this
          simp [GTerm.isName] at hq
      | func g bs =>
          have hfg : f = g := by
            have := h fun _ => .fresh 0
            simp only [eval_func, GTerm.func.injEq] at this
            exact this.1
          subst hfg
          have hmap : ∀ θ : TermValuation TSig, args.map (eval · θ) = bs.map (eval · θ) :=
            fun θ => by
              have := h θ
              simp only [eval_func, GTerm.func.injEq, true_and] at this
              exact this
          simp only [namesOnly_func, List.all_eq_true] at hp hq
          congr 1
          -- the arguments, pairwise, by the hypothesis of induction
          have key : ∀ xs ys : List (GTermPattern TSig), (∀ x ∈ xs, x ∈ args) →
              (∀ y ∈ ys, y.namesOnly = true) →
              (∀ θ : TermValuation TSig, xs.map (eval · θ) = ys.map (eval · θ)) → xs = ys := by
            intro xs
            induction xs with
            | nil =>
                intro ys _ _ hm
                cases ys with
                | nil => rfl
                | cons b bs => have := hm fun _ => .fresh 0; simp at this
            | cons a as iha =>
                intro ys hsub hys hm
                cases ys with
                | nil => have := hm fun _ => .fresh 0; simp at this
                | cons b bs =>
                    have hab : ∀ θ : TermValuation TSig, a.eval θ = b.eval θ := fun θ => by
                      have := hm θ
                      simp only [List.map_cons, List.cons.injEq] at this
                      exact this.1
                    have hrest : ∀ θ : TermValuation TSig,
                        as.map (eval · θ) = bs.map (eval · θ) := fun θ => by
                      have := hm θ
                      simp only [List.map_cons, List.cons.injEq] at this
                      exact this.2
                    have ha := hsub a List.mem_cons_self
                    rw [ih a ha b (hp a ha) (hys b List.mem_cons_self) hab,
                      iha bs (fun x hx => hsub x (List.mem_cons_of_mem _ hx))
                        (fun y hy => hys y (List.mem_cons_of_mem _ hy)) hrest]
          exact key args bs (fun _ hx => hx) hq hmap

/-- **Two lists of patterns whose concrete terms are names, with one value under every valuation,
are one list** (`eq_of_eval_eq`). -/
theorem eq_of_map_eval_eq : ∀ (args bs : List (GTermPattern TSig)),
    (∀ a ∈ args, a.namesOnly = true) → (∀ b ∈ bs, b.namesOnly = true) →
    (∀ θ, args.map (eval · θ) = bs.map (eval · θ)) → args = bs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by have := h fun _ => .fresh 0; simp at this
  | _ :: _, [], _, _, h => by have := h fun _ => .fresh 0; simp at this
  | a :: as, b :: bs, ha, hb, h => by
      have hab : ∀ θ : TermValuation TSig, a.eval θ = b.eval θ := fun θ => by
        have := h θ
        simp only [List.map_cons, List.cons.injEq] at this
        exact this.1
      have hrest : ∀ θ : TermValuation TSig, as.map (eval · θ) = bs.map (eval · θ) := fun θ => by
        have := h θ
        simp only [List.map_cons, List.cons.injEq] at this
        exact this.2
      rw [eq_of_eval_eq a b (ha a List.mem_cons_self) (hb b List.mem_cons_self) hab,
        eq_of_map_eval_eq as bs (fun x hx => ha x (List.mem_cons_of_mem _ hx))
          (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hrest]

end GTermPattern

namespace GFactPattern

variable {Sig : GProtocolSignature}

/-- **Every concrete term of the fact is a name** (`GTermPattern.namesOnly`). -/
def namesOnly : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => t.namesOnly
  | .ProtoFact _ args => args.all GTermPattern.namesOnly

/-- A substitution by patterns whose concrete terms are names keeps a fact so. -/
theorem namesOnly_subst {σ : TermMetaId → Sig.GTermPattern}
    (hσ : ∀ m, (σ m).namesOnly = true) (F : GFactPattern Sig) (hF : F.namesOnly = true) :
    (F.subst σ).namesOnly = true := by
  cases F with
  | In t | Out t | Fr t | KD t | KU t =>
      exact GTermPattern.namesOnly_subst hσ t hF
  | ProtoFact s args =>
      simp only [namesOnly, subst, List.all_eq_true, List.mem_map] at hF ⊢
      rintro _ ⟨q, hq, rfl⟩
      exact GTermPattern.namesOnly_subst hσ q (hF q hq)

/-- **Two facts whose concrete terms are names, with one value under every valuation, are one
fact** (`GTermPattern.eq_of_eval_eq`). -/
theorem eq_of_eval_eq (F G : GFactPattern Sig) (hF : F.namesOnly = true)
    (hG : G.namesOnly = true) (h : ∀ θ, F.eval θ = G.eval θ) : F = G := by
  have hθ₀ := h fun _ => .fresh 0
  cases F <;> cases G <;> simp only [eval, reduceCtorEq] at hθ₀
  case ProtoFact.ProtoFact s args s' bs =>
    simp only [GFact.ProtoFact.injEq] at hθ₀
    obtain ⟨rfl, -⟩ := hθ₀
    simp only [namesOnly, List.all_eq_true] at hF hG
    refine congrArg _ (GTermPattern.eq_of_map_eval_eq args bs hF hG fun θ => ?_)
    have := h θ
    simp only [eval, GFact.ProtoFact.injEq, true_and] at this
    exact this
  all_goals
    rename_i t u
    exact congrArg _ (GTermPattern.eq_of_eval_eq t u hF hG fun θ => by
      have := h θ
      simp only [eval] at this
      injection this)

end GFactPattern

end Tamalean.Core

namespace Tamalean.Core.Refutation.Checker

open Tamalean.Core

variable {Sig : GProtocolSignature}

/-- **The constraint writes names only as concrete terms** where the condition on the steps'
instances reads it (`GTermPattern.namesOnly`): a positive equation, of which the definitions are
read; a premise, a fresh name taken, a fact in a state and a conclusion; and a node, in its
instance and its rule's premises and conclusions.  Every other constraint is so. -/
def Constraint.namesOnly : Constraint Sig → Bool
  | .formula (.atom true (.mEq a b)) => a.namesOnly && b.namesOnly
  | .premiseAt F _ | .factInState F _ | .conclusionAt F _ => F.namesOnly
  | .frPremise t _ => t.namesOnly
  | .node _ n => n.inst.all GTermPattern.namesOnly &&
      n.rule.rule.premises.all GFactPattern.namesOnly &&
      n.rule.rule.conclusions.all GFactPattern.namesOnly
  | _ => true

/-- **The context writes names only as concrete terms** (`Constraint.namesOnly`): no equation,
fact or node of it writes a compound ground term as one concrete term, such as
`.concrete (pair(a, b))` for `pair(.concrete a, .concrete b)`.  A model of the frontend writes
only public names as concrete terms. -/
def Ctx.namesOnlyB (ctx : Ctx Sig) : Bool := ctx.all Constraint.namesOnly

/-! ## Definitions read off equations that write names only -/

/-- The parts an equation splits into write names only where its sides do. -/
theorem alignArgwise_namesOnly (argwise : Sig.FunSym → Bool) :
    ∀ (n : Nat) (l r : Sig.GTermPattern), l.namesOnly = true → r.namesOnly = true →
      ∀ p ∈ alignArgwise argwise n l r, p.1.namesOnly = true ∧ p.2.namesOnly = true := by
  intro n
  induction n with
  | zero =>
      intro l r hl hr p hp
      simp only [alignArgwise, List.mem_singleton] at hp
      subst hp
      exact ⟨hl, hr⟩
  | succ n ih =>
      intro l r hl hr p hp
      simp only [alignArgwise, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨hl, hr⟩
      · split at hp
        · rename_i f as g bs
          split_ifs at hp with hc
          · obtain ⟨⟨x, y⟩, hxy, hp⟩ := List.mem_flatMap.mp hp
            have hx := (List.of_mem_zip hxy).1
            have hy := (List.of_mem_zip hxy).2
            simp only [GTermPattern.namesOnly_func, List.all_eq_true] at hl hr
            exact ih x y (hl x hx) (hr y hy) p hp
          · simp at hp
        · simp at hp

/-- A definition read off a part whose sides write names only writes names only. -/
theorem orientWith_namesOnly (defs : List (TermMetaId × Sig.GTermPattern))
    {p : Sig.GTermPattern × Sig.GTermPattern} (hp : p.1.namesOnly = true ∧ p.2.namesOnly = true)
    {d : TermMetaId × Sig.GTermPattern} (hd : orientWith defs p = some d) :
    d.2.namesOnly = true := by
  obtain ⟨l, r⟩ := p
  cases l with
  | metaVar a =>
      cases r with
      | metaVar b =>
          simp only [orientWith] at hd
          split_ifs at hd <;> first | (simp at hd; done) | (cases hd; rfl)
      | concrete t => simp only [orientWith, Option.some.injEq] at hd; subst hd; exact hp.2
      | func f as => simp only [orientWith, Option.some.injEq] at hd; subst hd; exact hp.2
  | concrete t =>
      cases r with
      | metaVar b => simp only [orientWith, Option.some.injEq] at hd; subst hd; exact hp.1
      | concrete _ => simp [orientWith] at hd
      | func _ _ => simp [orientWith] at hd
  | func f as =>
      cases r with
      | metaVar b => simp only [orientWith, Option.some.injEq] at hd; subst hd; exact hp.1
      | concrete _ => simp [orientWith] at hd
      | func _ _ => simp [orientWith] at hd

/-- The definitions `addDef` keeps write names only where the parts they are read off do. -/
theorem foldl_addDef_namesOnly :
    ∀ (ps : List (Sig.GTermPattern × Sig.GTermPattern))
      (defs : List (TermMetaId × Sig.GTermPattern)),
      (∀ p ∈ ps, p.1.namesOnly = true ∧ p.2.namesOnly = true) →
      (∀ d ∈ defs, d.2.namesOnly = true) → ∀ d ∈ ps.foldl addDef defs, d.2.namesOnly = true
  | [], _, _, hdefs => hdefs
  | p :: ps, defs, hps, hdefs => by
      refine foldl_addDef_namesOnly ps (addDef defs p)
        (fun q hq => hps q (List.mem_cons_of_mem _ hq)) fun d hd => ?_
      unfold addDef at hd
      split at hd
      · exact hdefs d hd
      · rename_i d' hor
        split_ifs at hd
        · exact hdefs d hd
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact orientWith_namesOnly defs (hps p List.mem_cons_self) hor
          · exact hdefs d hd

/-- **Every definition of a context whose positive equations write names only writes names
only.** -/
theorem ctxDefs_namesOnly (T : GTheory Sig) {ctx : Ctx Sig}
    (h : ∀ a b, Constraint.formula (.atom true (.mEq a b)) ∈ ctx →
      a.namesOnly = true ∧ b.namesOnly = true) :
    ∀ d ∈ ctxDefs T ctx, d.2.namesOnly = true :=
  foldl_addDef_namesOnly _ [] (fun p hp => by
    obtain ⟨c, hc, hp⟩ := List.mem_flatMap.mp (List.mem_reverse.mp hp)
    split at hp
    · rename_i a b
      obtain ⟨ha, hb⟩ := h a b hc
      exact alignArgwise_namesOnly T.argwise alignDepth a b ha hb p hp
    · simp at hp) (by simp)

/-- Substituting definitions that write names only, any number of times, keeps a pattern
writing names only. -/
theorem resolveN_namesOnly {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, d.2.namesOnly = true) :
    ∀ (k : Nat) (p : Sig.GTermPattern), p.namesOnly = true →
      (resolveN defs k p).namesOnly = true := by
  have hσ : ∀ m, (defsSubst defs m).namesOnly = true := fun m => by
    unfold defsSubst
    split
    · rename_i d hfind
      exact hdefs d (List.mem_of_find?_eq_some hfind)
    · rfl
  intro k
  induction k with
  | zero => intro p hp; exact hp
  | succ k ih =>
      intro p hp
      simp only [resolveN]
      split
      · exact hp
      · exact ih _ (GTermPattern.namesOnly_subst hσ p hp)

end Tamalean.Core.Refutation.Checker


namespace Tamalean.Core.Refutation.Search

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}

/-- **`F` is a conclusion of a node of `C` at `#s`**: `C` records a node at `#s` that has a
conclusion that every solution of `C`'s equations makes one with `F` (`FactsUnified`). -/
def ConclusionOfNode (C : Ctx Sig) (F : GFactPattern Sig) (s : TimeMetaId) : Prop :=
  ∃ n P, Constraint.node s n ∈ C ∧ P ∈ n.conclusions ∧ FactsUnified C F P

/-- **The constraint is a fact of a node at its slot**, under every solution of `C`'s equations:
a premise, a fresh name taken or a fact in a state is a premise of a node of `C` at its slot
(`PremiseOfNode`), and a conclusion is a conclusion of one (`ConclusionOfNode`).  Every other
constraint is so. -/
def OfNodeAt (C : Ctx Sig) : Constraint Sig → Prop
  | .premiseAt F s | .factInState F s => PremiseOfNode C F s
  | .frPremise t s => PremiseOfNode C (.Fr t) s
  | .conclusionAt F s => ConclusionOfNode C F s
  | _ => True

/-- **A constraint of a leaf that the condition on the steps' instances may report, as far as it
is known**: the leaf writes a compound ground term as one concrete term (`Ctx.namesOnlyB`); or
the constraint is a fact of no node at its slot (`OfNodeAt`) and is a fact in a state, at a slot
in the class of the slot of a node, or a conclusion. -/
def NotOfStepUnanswered (ctx : Ctx Sig) (c : Constraint Sig) : Prop :=
  ctx.namesOnlyB = false ∨ ¬OfNodeAt ctx c ∧
    ((∃ F s, c = .factInState F s ∧ ∃ u n, Constraint.node u n ∈ ctx ∧
        classRep (slotClasses (readCtx ctx)) u.val = classRep (slotClasses (readCtx ctx)) s.val) ∨
      ∃ F s, c = .conclusionAt F s)

end Tamalean.Core.Refutation.Search

namespace Tamalean.Core.Refutation.SolvedForm

open Tamalean.Core Tamalean.Core.Refutation Tamalean.Core.Refutation.Checker
open Tamalean.Core.Refutation.Search

variable {Sig : GProtocolSignature}

/-! ## The facts of a leaf that writes names only, after its definitions -/

/-- At a context that writes names only, the definitions of its expansion write names only. -/
theorem defs_namesOnly (T : GTheory Sig) {ctx : Ctx Sig} (h : ctx.namesOnlyB = true) :
    ∀ d ∈ ctxDefs T (readCtx ctx), d.2.namesOnly = true :=
  ctxDefs_namesOnly T fun a b hab => by
    have hm := mem_of_mem_expand_atom (a := .mEq a b) (fun _ _ h => by cases h) hab
    have := List.all_eq_true.mp h _ hm
    simpa [Constraint.namesOnly] using this

/-- A fact that writes names only, after the definitions of a context that writes names only,
writes names only. -/
theorem resFact_namesOnly {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} (h : ctx.namesOnlyB = true) {F : GFactPattern Sig}
    (hF : F.namesOnly = true) :
    ((View.of registry (readCtx ctx) cert).resFact F).namesOnly = true := by
  simp only [View.resFact, resolveFact, View.of]
  exact GFactPattern.namesOnly_subst (fun m => resolveN_namesOnly
    (defs_namesOnly registry.theory h) _ _ rfl) F hF

/-- **At a leaf that passes the condition on equations and writes names only, two facts that
write names only and that every solution of the leaf's equations makes one are one after the
leaf's definitions**: they have one value under every valuation (`unifies_resolve`), and two
facts that write names only with that are one (`GFactPattern.eq_of_eval_eq`). -/
theorem resFact_eq_of_factsUnified {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} (hT : registry.theory.constructorStructural = true)
    (hnd : NoDestructor ctx) (hnames : ctx.namesOnlyB = true)
    (heq : equationFailure registry (View.of registry (readCtx ctx) cert) (readCtx ctx) = none)
    {F G : GFactPattern Sig} (hF : F.namesOnly = true) (hG : G.namesOnly = true)
    (hu : FactsUnified ctx F G) :
    (View.of registry (readCtx ctx) cert).resFact F =
      (View.of registry (readCtx ctx) cert).resFact G :=
  GFactPattern.eq_of_eval_eq _ _ (resFact_namesOnly hnames hF) (resFact_namesOnly hnames hG)
    fun θ => by
      simp only [View.resFact, resolveFact, GFactPattern.eval_subst]
      exact hu _ (unifies_resolve hT hnd heq θ)

/-- A premise or a conclusion of a node of a context that writes names only writes names
only. -/
theorem node_fact_namesOnly {ctx : Ctx Sig} (h : ctx.namesOnlyB = true) {s : TimeMetaId}
    {n : Checker.Node Sig} (hn : Constraint.node s n ∈ ctx) {P₀ : GFactPattern Sig}
    (hP₀ : P₀ ∈ n.rule.rule.premises ∨ P₀ ∈ n.rule.rule.conclusions) :
    (P₀.subst n.σ).namesOnly = true := by
  have := List.all_eq_true.mp h _ hn
  simp only [Constraint.namesOnly, Bool.and_eq_true, List.all_eq_true] at this
  obtain ⟨⟨hi, hp⟩, hc⟩ := this
  refine GFactPattern.namesOnly_subst (fun m => ?_) P₀ (hP₀.elim (hp _) (hc _))
  simp only [Checker.Node.σ, List.getD_eq_getElem?_getD]
  cases hm : n.inst[m.val]? with
  | none => rfl
  | some p => exact hi p (List.mem_of_getElem? hm)

/-- **A premise of a node at `#s` that every solution makes one with `F` is, after the leaf's
definitions, a premise of the instance of a step of the class of `#s`**, as the check reads it,
at a leaf that passes the condition on equations and writes names only: the node's instance is
such a step (`mem_stepsAt_of_node`). -/
theorem premise_of_premiseOfNode {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} (hT : registry.theory.constructorStructural = true)
    (hnd : NoDestructor ctx) (hnames : ctx.namesOnlyB = true)
    (heq : equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) = none)
    {F : GFactPattern Sig} {s : TimeMetaId} (hF : F.namesOnly = true)
    (h : PremiseOfNode ctx F s) :
    ∃ R n, (R, n) ∈ (View.of registry (readCtx ctx) (cert.withNodes ctx)).stepsAt s ∧
      ((View.of registry (readCtx ctx) (cert.withNodes ctx)).premises R n).contains
        ((View.of registry (readCtx ctx) (cert.withNodes ctx)).resFact F) = true := by
  obtain ⟨n, P, hn, hP, hu⟩ := h
  obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
  refine ⟨_, _, mem_stepsAt_of_node (cert := cert) hn, ?_⟩
  rw [resFact_eq_of_factsUnified hT hnd hnames heq hF (node_fact_namesOnly hnames hn (.inl hP₀))
    hu]
  exact premises_contains_of_node hP₀

/-- **A conclusion of a node at `#s` that every solution makes one with `F` is, after the leaf's
definitions, a conclusion of the instance of a step of the class of `#s`**, as the check reads
it, at a leaf that passes the condition on equations and writes names only. -/
theorem conclusion_of_conclusionOfNode {registry : GRuleRegistry Sig} {ctx : Ctx Sig}
    {cert : Certificate Sig} (hT : registry.theory.constructorStructural = true)
    (hnd : NoDestructor ctx) (hnames : ctx.namesOnlyB = true)
    (heq : equationFailure registry (View.of registry (readCtx ctx) (cert.withNodes ctx))
      (readCtx ctx) = none)
    {F : GFactPattern Sig} {s : TimeMetaId} (hF : F.namesOnly = true)
    (h : ConclusionOfNode ctx F s) :
    ∃ R n, (R, n) ∈ (View.of registry (readCtx ctx) (cert.withNodes ctx)).stepsAt s ∧
      ((View.of registry (readCtx ctx) (cert.withNodes ctx)).conclusions R n).contains
        ((View.of registry (readCtx ctx) (cert.withNodes ctx)).resFact F) = true := by
  obtain ⟨n, P, hn, hP, hu⟩ := h
  obtain ⟨P₀, hP₀, rfl⟩ := List.mem_map.mp hP
  refine ⟨_, _, mem_stepsAt_of_node (cert := cert) hn, ?_⟩
  rw [resFact_eq_of_factsUnified hT hnd hnames heq hF (node_fact_namesOnly hnames hn (.inr hP₀))
    hu]
  exact conclusions_contains_of_node hP₀

/-- **A slot whose class has a step, as the check reads a leaf whose certificate has no node of
its own, is in the class of the slot of a node of the leaf.** -/
theorem node_of_stepAt {registry : GRuleRegistry Sig} {ctx : Ctx Sig} {cert : Certificate Sig}
    (hc : cert.nodes = []) {s : TimeMetaId}
    (h : ((View.of registry (readCtx ctx) (cert.withNodes ctx)).stepAt s).isSome = true) :
    ∃ u n, Constraint.node u n ∈ ctx ∧
      classRep (slotClasses (readCtx ctx)) u.val = classRep (slotClasses (readCtx ctx)) s.val := by
  simp only [View.stepAt, Option.isSome_map, List.find?_isSome] at h
  obtain ⟨e, he, hrep⟩ := h
  obtain ⟨hnode, -, -, he1⟩ := View.mem_nodes_of_mem_steps he
  simp only [Certificate.withNodes, hc, List.nil_append, List.mem_reverse,
    List.mem_filterMap] at hnode
  obtain ⟨d, hd, hde⟩ := hnode
  cases d with
  | node u n =>
      simp only [Option.some.injEq] at hde
      refine ⟨u, n, hd, ?_⟩
      have h1 : e.1 = classRep (slotClasses (readCtx ctx)) s.val := by
        rw [beq_iff_eq] at hrep
        exact hrep
      rw [← h1, he1, ← hde]
  | _ => cases hde

/-! ## What the condition on the steps' instances reports -/

/-- **What the condition on the steps' instances reports, at a leaf the search reaches**: a
constraint of the leaf itself, at a leaf whose certificate has no node of its own and that passes
the condition on equations, which is a premise or a fresh name taken that no step of its slot's
class has as a premise after the definitions, a conclusion that none has as a conclusion, or a
fact in a state at a slot whose class has a step, none of which has it as a premise. -/
theorem notOfStep_cases {registry : GRuleRegistry Sig} {refs : List (SourceRefinement registry)}
    {D : CriteriaData Sig} {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig}
    {c : Constraint Sig}
    (hf : leafFailure registry refs D lemmas l = .ok (some (.graph (.notOfStep c)))) :
    ∃ cert : Certificate Sig, cert.nodes = [] ∧
      equationFailure registry (View.of registry (readCtx l.ctx) (cert.withNodes l.ctx))
        (readCtx l.ctx) = none ∧ c ∈ l.ctx ∧
      ((∃ F s, c = .premiseAt F s ∧ ¬∃ R n,
          (R, n) ∈ (View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).stepsAt s ∧
          ((View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).premises R n).contains
            ((View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).resFact F) = true) ∨
        (∃ t s, c = .frPremise t s ∧ ¬∃ R n,
          (R, n) ∈ (View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).stepsAt s ∧
          ((View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).premises R n).contains
            ((View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).resFact (.Fr t)) =
              true) ∨
        (∃ F s, c = .conclusionAt F s ∧ ¬∃ R n,
          (R, n) ∈ (View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).stepsAt s ∧
          ((View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).conclusions R n).contains
            ((View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).resFact F) = true) ∨
        (∃ F s, c = .factInState F s ∧
          ((View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).stepAt s).isSome = true ∧
          ¬∃ R n,
          (R, n) ∈ (View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).stepsAt s ∧
          ((View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).premises R n).contains
            ((View.of registry (readCtx l.ctx) (cert.withNodes l.ctx)).resFact F) = true)) := by
  obtain ⟨cert, hcert, hff⟩ := firstFailure_of_leafFailure hf
  have hmem := mem_of_notOfStep hf
  rcases firstFailure_eq_some hff with h | ⟨h0, h | ⟨-, h | ⟨-, h | ⟨-, h | ⟨-, h | h⟩⟩⟩⟩⟩
  · obtain ⟨_, h⟩ := equationFailure_eq_some h; cases h
  · rcases classFailure_eq_some h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, h⟩ <;> cases h
  · obtain ⟨_, _, h⟩ := layoutFailure_eq_some h; cases h
  · refine ⟨cert, certificateOf_nodes hcert, h0, hmem, ?_⟩
    unfold instanceFailure at h
    rcases orElse_eq_some_cases h with h | ⟨-, h⟩
    swap
    · obtain ⟨⟨_, R, n⟩, -, h⟩ := List.exists_of_findSome?_eq_some h
      obtain ⟨c', -, hc'⟩ := List.exists_of_findSome?_eq_some h
      dsimp only at hc'
      split at hc' <;> cases hc'
    obtain ⟨d, -, hdv⟩ := List.exists_of_findSome?_eq_some h
    dsimp only at hdv
    -- the step that would have the constraint
    have none_of : ∀ {α : Type} {L : List α} {p : α → Bool},
        ¬(L.any p = true) → ¬∃ x ∈ L, p x = true := fun hno ⟨x, hx, hp⟩ =>
      hno (List.any_eq_true.mpr ⟨x, hx, hp⟩)
    -- the reported constraint is the one the condition reads
    have hcd : ∀ d', some (Failure.graph (GraphFailure.notOfStep d')) =
        some (Failure.graph (GraphFailure.notOfStep c)) → c = d' := fun d' h' => by
      simp only [Option.some.injEq, Failure.graph.injEq, GraphFailure.notOfStep.injEq] at h'
      exact h'.symm
    cases d with
    | premiseAt F s =>
        dsimp only at hdv
        split at hdv
        · cases hdv
        · rename_i hno
          obtain rfl := hcd _ hdv
          exact .inl ⟨F, s, rfl, fun ⟨R, n, hx, hp⟩ => none_of hno ⟨(R, n), hx, hp⟩⟩
    | frPremise t s =>
        dsimp only at hdv
        split at hdv
        · cases hdv
        · rename_i hno
          obtain rfl := hcd _ hdv
          exact .inr (.inl ⟨t, s, rfl, fun ⟨R, n, hx, hp⟩ => none_of hno ⟨(R, n), hx, hp⟩⟩)
    | conclusionAt F s =>
        dsimp only at hdv
        split at hdv
        · cases hdv
        · split at hdv
          · cases hdv
          · rename_i hno
            obtain rfl := hcd _ hdv
            exact .inr (.inr (.inl ⟨F, s, rfl, fun ⟨R, n, hx, hp⟩ =>
              none_of hno ⟨(R, n), hx, hp⟩⟩))
    | factInState F s =>
        dsimp only at hdv
        split at hdv
        · rename_i st hst
          split at hdv
          · cases hdv
          · rename_i hno
            obtain rfl := hcd _ hdv
            exact .inr (.inr (.inr ⟨F, s, rfl, by rw [hst]; rfl,
              fun ⟨R, n, hx, hp⟩ => none_of hno ⟨(R, n), hx, hp⟩⟩))
        · cases hdv
    | _ => simp at hdv
  · obtain ⟨_, h⟩ := supplyFailure_eq_some h; cases h
  · obtain ⟨_, h⟩ := actionFailure_eq_some h; cases h
  · rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> cases h

/-- **The condition on the steps' instances reports no constraint that is a fact of a node at its
slot** (`OfNodeAt`), at a leaf the search reaches that writes names only: the node's instance is
a step of the slot's class that has the fact, after the leaf's definitions
(`premise_of_premiseOfNode`, `conclusion_of_conclusionOfNode`). -/
theorem leafFailure_ne_notOfStep_of_ofNodeAt {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig}
    (hT : registry.theory.constructorStructural = true) (hnd : NoDestructor l.ctx)
    (hnames : l.ctx.namesOnlyB = true) {c : Constraint Sig} (hc : OfNodeAt l.ctx c) :
    leafFailure registry refs D lemmas l ≠ .ok (some (.graph (.notOfStep c))) := by
  intro hf
  obtain ⟨cert, -, heq, hmem, h⟩ := notOfStep_cases hf
  have hcn := List.all_eq_true.mp hnames c hmem
  rcases h with ⟨F, s, rfl, hno⟩ | ⟨t, s, rfl, hno⟩ | ⟨F, s, rfl, hno⟩ | ⟨F, s, rfl, -, hno⟩
  · exact hno (premise_of_premiseOfNode hT hnd hnames heq hcn hc)
  · exact hno (premise_of_premiseOfNode hT hnd hnames heq hcn hc)
  · exact hno (conclusion_of_conclusionOfNode hT hnd hnames heq hcn hc)
  · exact hno (premise_of_premiseOfNode hT hnd hnames heq hcn hc)

/-- **What the condition on the steps' instances can report at a leaf the search reaches** is a
constraint for which the gap is stated (`NotOfStepUnanswered`), where every premise the leaf
records loosely is a premise of a node at its slot (`ConsumptionsTied`, a conjunct of the
invariant of reached contexts): at a leaf that writes names only, a constraint that is a fact of
a node at its slot is not reported (`leafFailure_ne_notOfStep_of_ofNodeAt`); a premise and a
fresh name taken are such facts; and a fact in a state is reported only at a slot whose class has
a step, which is a node of the leaf (`node_of_stepAt`). -/
theorem notOfStepUnanswered_of_leafFailure {registry : GRuleRegistry Sig}
    {refs : List (SourceRefinement registry)} {D : CriteriaData Sig}
    {lemmas : List (NNFFormula Sig)} {l : OpenLeaf Sig}
    (hT : registry.theory.constructorStructural = true) (hnd : NoDestructor l.ctx)
    (htied : ConsumptionsTied l.ctx) {c : Constraint Sig}
    (hf : leafFailure registry refs D lemmas l = .ok (some (.graph (.notOfStep c)))) :
    NotOfStepUnanswered l.ctx c := by
  cases hnames : l.ctx.namesOnlyB
  · exact .inl hnames
  refine .inr ⟨fun hc => leafFailure_ne_notOfStep_of_ofNodeAt hT hnd hnames hc hf, ?_⟩
  obtain ⟨cert, hcn, -, hmem, h⟩ := notOfStep_cases hf
  rcases h with ⟨F, s, rfl, hno⟩ | ⟨t, s, rfl, hno⟩ | ⟨F, s, rfl, -⟩ | ⟨F, s, rfl, hst, -⟩
  · exact absurd (htied.1 F s hmem) fun hc =>
      leafFailure_ne_notOfStep_of_ofNodeAt (c := .premiseAt F s) hT hnd hnames hc hf
  · exact absurd (htied.2 t s hmem) fun hc =>
      leafFailure_ne_notOfStep_of_ofNodeAt (c := .frPremise t s) hT hnd hnames hc hf
  · exact .inr ⟨F, s, rfl⟩
  · exact .inl ⟨F, s, rfl, node_of_stepAt hcn hst⟩

end Tamalean.Core.Refutation.SolvedForm
