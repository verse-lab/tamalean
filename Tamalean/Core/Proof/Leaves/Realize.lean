import Tamalean.Core.Normalized.NodeSound

/-!
# A leaf's constraints as hypotheses

A leaf of a refutation is a goal `CtxRealized registry dt ctx → False`: no valuation makes every
constraint of `ctx` hold on the trace `dt`.  Lean's automation (`omega`, `grind`) closes such a
goal once the constraints are hypotheses, but not in the form `Constraint.holds` states them:
there a fact is `T.normFact (F.eval tv)` and a term `T.normTerm (p.eval tv)`, the normalizer is a
function the automation cannot see through, and two patterns of one message look unrelated.

`realC` is the same meaning in a normal form:

* the valuation is of **normal forms** (`NormalVal`: `nv x` is its own normal form; `nvOf T tv`
  is the valuation of the normal forms of `tv`);
* a term (`realTerm`) is a constructor tree: at a symbol the carrier normalizes argument-wise
  (`GTheory.argwise`) it is the application of the symbol to the realized arguments, and only
  at the other symbols (destructors, the symbols of an equational theory) `T.normTerm` of it;
* facts and actions (`realFact`, `realAction`) are constructor applications of realized terms;
* what a constraint says about a step is a named predicate (`RuleAt`, `PremAt`, `LinPremAt`,
  `ConcAt`, `InState`, and `GDetailedTrace.actionAtIdx` for a logged action), about which the
  translation lemmas of `Lemmas.lean` are stated; a node is `NodeAt`, the step's rule and the
  realized values of its parameters, each paired with the parameter; an edge is the ordering of
  its two time points and `EdgeAt`, the provider assignment's word that the one conclusion
  supplies the other's premise; a chain between two positions
  (`Constraint.chain`) is the ordering of its two time points and `DeconPath`, the path of such
  edges through deconstruction steps;
* an irreducible pattern (`Constraint.irreducible`) is the equation that its instance under the
  valuation, a constructor tree at every symbol, is its own normal form; one up to the
  arrangement of AC factors (`Constraint.irreducibleAC`), that the normal form of that instance
  is its canonical arrangement (`GTheory.acCanon`);
* time points are `Nat`s: an ordering is `<` and an equation `=` of two of them;
* a message quantifier ranges over normal forms, with the sort of its variable as a hypothesis.

So equal normal forms of two constructor trees are equal arguments and different heads are
distinct: constructor injectivity and distinctness, which `grind`'s congruence closure knows.

**The realization lemma** (`ctxRealized_elim`) turns the leaf into
`∀ nv iv π, Providers dt π → NormalVal nv → realC c₁ → … → realC cₙ → False` (`RealImp`) in one
step, for every context, where `π` is the trace's provider assignment, which the edges read.  On
a literal context each `realC cₖ` unfolds, by computation alone, to a proposition over `nv`, `iv`,
`π` and the trace; the prelude of the leaf tactics (`realizeLeaf`, in the engine)
states those propositions as they unfold and leaves their check to the kernel, so no `simp`
runs.  Nothing here depends on the plan or on the checker.
-/

namespace Tamalean.Core.Refutation.Leaf

open Tamalean.Core Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## Terms, facts, actions -/

/-- A valuation of normal forms. -/
def NormalVal (T : GTheory Sig) (nv : Sig.TermValuation) : Prop :=
  ∀ x, T.normTerm (nv x) = nv x

/-- The valuation of the normal forms of `tv`. -/
def nvOf (T : GTheory Sig) (tv : Sig.TermValuation) : Sig.TermValuation :=
  fun x => T.normTerm (tv x)

theorem nvOf_normal (T : GTheory Sig) (tv : Sig.TermValuation) : NormalVal T (nvOf T tv) :=
  fun x => T.normTerm_idempotent (tv x)

mutual
/-- The normal form of a pattern's value under a valuation of normal forms, as a constructor
tree wherever the carrier normalizes argument-wise.  A name is its own normal form
(`GTheory.atomsFixed`). -/
def realTerm (T : GTheory Sig) (nv : Sig.TermValuation) : Sig.GTermPattern → Sig.GTerm
  | .metaVar x => nv x
  | .fresh n => .fresh n
  | .const c => .const c
  | .func f args =>
      bif T.argwise f then .func f (realTerms T nv args)
      else T.normTerm (.func f (realTerms T nv args))
/-- `realTerm` on a list of patterns. -/
def realTerms (T : GTheory Sig) (nv : Sig.TermValuation) :
    List Sig.GTermPattern → List Sig.GTerm
  | [] => []
  | p :: ps => realTerm T nv p :: realTerms T nv ps
end

mutual
/-- A realized term is the normal form of the pattern's value. -/
theorem realTerm_eq (T : GTheory Sig) (tv : Sig.TermValuation) :
    ∀ p : Sig.GTermPattern, realTerm T (nvOf T tv) p = T.normTerm (p.eval tv)
  | .metaVar x => rfl
  | .fresh n => (T.atomsFixed.1 n).symm
  | .const c => (T.atomsFixed.2 c).symm
  | .func f args => by
      have ih := realTerms_eq T tv args
      rw [realTerm, GTermPattern.eval_func, ih]
      cases hf : T.argwise f with
      | true =>
          rw [Bool.cond_true, T.argwise_sound f hf]
      | false =>
          rw [Bool.cond_false]
          refine T.normFunc_congr f _ _ ?_
          rw [List.map_map]
          exact List.map_congr_left fun a _ => T.normTerm_idempotent a
/-- `realTerm_eq` on a list of patterns. -/
theorem realTerms_eq (T : GTheory Sig) (tv : Sig.TermValuation) :
    ∀ ps : List Sig.GTermPattern,
      realTerms T (nvOf T tv) ps = (ps.map (·.eval tv)).map T.normTerm
  | [] => rfl
  | p :: ps => by
      rw [realTerms, realTerm_eq T tv p, realTerms_eq T tv ps]
      rfl
end

/-- The normal form of a fact pattern's value under a valuation of normal forms. -/
def realFact (T : GTheory Sig) (nv : Sig.TermValuation) : GFactPattern Sig → GFact Sig
  | .In t => .In (realTerm T nv t)
  | .Out t => .Out (realTerm T nv t)
  | .Fr t => .Fr (realTerm T nv t)
  | .KD t => .KD (realTerm T nv t)
  | .KU t => .KU (realTerm T nv t)
  | .ProtoFact s args => .ProtoFact s (realTerms T nv args)

theorem realFact_eq (T : GTheory Sig) (tv : Sig.TermValuation) (F : GFactPattern Sig) :
    realFact T (nvOf T tv) F = F.evalT T tv := by
  cases F <;>
    simp [realFact, GFactPattern.evalT, GFactPattern.eval, T.normFact_eq, GFact.mapTerms,
      realTerm_eq, realTerms_eq]

/-- The normal form of an action pattern's value under a valuation of normal forms. -/
def realAction (T : GTheory Sig) (nv : Sig.TermValuation) :
    GActionPattern Sig.toGActionSignature → GAction Sig.toGActionSignature
  | .Fresh t => .Fresh (realTerm T nv t)
  | .K t => .K (realTerm T nv t)
  | .KU t => .KU (realTerm T nv t)
  | .ProtoAction a args => .ProtoAction a (realTerms T nv args)

theorem realAction_eq (T : GTheory Sig) (tv : Sig.TermValuation)
    (A : GActionPattern Sig.toGActionSignature) :
    realAction T (nvOf T tv) A = A.evalT T tv := by
  cases A <;>
    simp [realAction, GActionPattern.evalT, GActionPattern.eval, T.normAction_eq,
      GAction.mapTerms, realTerm_eq, realTerms_eq]

/-! ## What a constraint says about a step -/

/-- The step at `i` fires the rule `r`. -/
def RuleAt (dt : GDetailedTrace Sig) (r : GLawfulProtocolRule Sig) (i : Nat) : Prop :=
  ∃ h : i < dt.length, (dt[i]'h).lawfulRule = r

/-- `f` is a premise of the step at `i`. -/
def PremAt (dt : GDetailedTrace Sig) (f : GFact Sig) (i : Nat) : Prop :=
  ∃ h : i < dt.length, f ∈ (dt[i]'h).premise

/-- `f` is a linear premise of the step at `i`: the step consumes it. -/
def LinPremAt (dt : GDetailedTrace Sig) (f : GFact Sig) (i : Nat) : Prop :=
  ∃ h : i < dt.length, f ∈ filterLinear (dt[i]'h).premise

/-- `f` is a conclusion of the step at `i`. -/
def ConcAt (dt : GDetailedTrace Sig) (f : GFact Sig) (i : Nat) : Prop :=
  ∃ h : i < dt.length, f ∈ (dt[i]'h).conclusion

/-- `f` is in the state before the step at `i`. -/
def InState (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig) (f : GFact Sig)
    (i : Nat) : Prop :=
  ∃ s, GSteps registry initialState (dt.take i) s ∧ f ∈ s

/-- The step at `i` fires the rule `r`, and the normal form of its valuation at each parameter
`x` that `vals` pairs with a term `v` is `v`. -/
def NodeAt (T : GTheory Sig) (dt : GDetailedTrace Sig) (r : GLawfulProtocolRule Sig)
    (vals : List (TermMetaId × Sig.GTerm)) (i : Nat) : Prop :=
  ∃ h : i < dt.length, (dt[i]'h).lawfulRule = r ∧
    ∀ p ∈ vals, T.normTerm ((dt[i]'h).valuation p.1) = p.2

/-- **An edge on the trace**: conclusion `k` of the step at `i` supplies premise `l` of the step
at `j`, as the provider assignment `π` says, and the two facts are one. -/
def EdgeAt (dt : GDetailedTrace Sig) (π : Nat → Nat → Option (Nat × Nat)) (i k j l : Nat) :
    Prop :=
  π j l = some (i, k) ∧ ∃ f, dt.conclusion? i k = some f ∧ dt.premise? j l = some f

/-! ## Formulas -/

/-- An atom over valuations of normal forms and of time points. -/
def realAtom (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (nv : Sig.TermValuation) (iv : TimeValuation) : FormulaAtom Sig → Prop
  | .action A i => dt.actionAtIdx (realAction registry.theory nv A) (iv i)
  | .tLt i j => iv i < iv j
  | .tEq i j => iv i = iv j
  | .mEq a b => realTerm registry.theory nv a = realTerm registry.theory nv b

theorem realAtom_iff (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) (a : FormulaAtom Sig) :
    realAtom registry dt (nvOf registry.theory tv) iv a ↔ a.evalT registry.theory dt tv iv := by
  cases a with
  | action A i => simp only [realAtom, FormulaAtom.evalT, realAction_eq]
  | tLt i j => rfl
  | tEq i j => rfl
  | mEq a b => simp only [realAtom, FormulaAtom.evalT, realTerm_eq, GTheory.TermEq]

/-- A formula over a valuation of normal forms.  A message quantifier ranges over normal forms;
the sort of its variable is a hypothesis when it says something. -/
def realF (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig) :
    NNFFormula Sig → Sig.TermValuation → TimeValuation → Prop
  | .tt, _, _ => True
  | .ff, _, _ => False
  | .atom true a, nv, iv => realAtom registry dt nv iv a
  | .atom false a, nv, iv => ¬ realAtom registry dt nv iv a
  | .and a b, nv, iv => realF registry dt a nv iv ∧ realF registry dt b nv iv
  | .or a b, nv, iv => realF registry dt a nv iv ∨ realF registry dt b nv iv
  | .allM .msg x body, nv, iv =>
      ∀ t, registry.theory.normTerm t = t → realF registry dt body (nv.set x t) iv
  | .allM .fresh x body, nv, iv =>
      ∀ t, registry.theory.normTerm t = t → t.IsFresh → realF registry dt body (nv.set x t) iv
  | .allM .pub x body, nv, iv =>
      ∀ t, registry.theory.normTerm t = t → t.IsConst → realF registry dt body (nv.set x t) iv
  | .exM .msg x body, nv, iv =>
      ∃ t, registry.theory.normTerm t = t ∧ realF registry dt body (nv.set x t) iv
  | .exM .fresh x body, nv, iv =>
      ∃ t, registry.theory.normTerm t = t ∧ t.IsFresh ∧ realF registry dt body (nv.set x t) iv
  | .exM .pub x body, nv, iv =>
      ∃ t, registry.theory.normTerm t = t ∧ t.IsConst ∧ realF registry dt body (nv.set x t) iv
  | .allT i body, nv, iv => ∀ k, realF registry dt body nv (iv.set i k)
  | .exT i body, nv, iv => ∃ k, realF registry dt body nv (iv.set i k)

theorem nvOf_set (T : GTheory Sig) (tv : Sig.TermValuation) (x : TermMetaId) (t : Sig.GTerm) :
    (nvOf T tv).set x (T.normTerm t) = nvOf T (tv.set x (T.normTerm t)) := by
  funext y
  simp only [TermValuation.set, nvOf]
  split
  · exact (T.normTerm_idempotent t).symm
  · rfl

theorem realF_iff (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig) :
    ∀ (φ : NNFFormula Sig) (tv : Sig.TermValuation) (iv : TimeValuation),
      realF registry dt φ (nvOf registry.theory tv) iv ↔ φ.evalT registry.theory dt tv iv := by
  intro φ
  induction φ with
  | tt => intro tv iv; simp [realF, NNFFormula.evalT]
  | ff => intro tv iv; simp [realF, NNFFormula.evalT]
  | atom pol a =>
      intro tv iv
      cases pol <;> simp only [realF, NNFFormula.evalT, realAtom_iff]
  | and a b iha ihb => intro tv iv; simp only [realF, NNFFormula.evalT, iha, ihb]
  | or a b iha ihb => intro tv iv; simp only [realF, NNFFormula.evalT, iha, ihb]
  | allT i body ih => intro tv iv; simp only [realF, NNFFormula.evalT, ih]
  | exT i body ih => intro tv iv; simp only [realF, NNFFormula.evalT, ih]
  | allM s x body ih =>
      intro tv iv
      have key : ∀ t, realF registry dt body ((nvOf registry.theory tv).set x
            (registry.theory.normTerm t)) iv ↔
          body.evalT registry.theory dt (tv.set x (registry.theory.normTerm t)) iv := by
        intro t; rw [nvOf_set]; exact ih _ _
      cases s <;> simp only [realF, NNFFormula.evalT, VarSort.ok]
      · constructor
        · intro h t _
          exact (key t).mp (h _ (registry.theory.normTerm_idempotent t))
        · intro h t ht
          have := (key t).mpr (h t trivial)
          rwa [ht] at this
      · constructor
        · intro h t hok
          exact (key t).mp (h _ (registry.theory.normTerm_idempotent t) hok)
        · intro h t ht hok
          have := (key t).mpr (h t (by rwa [ht]))
          rwa [ht] at this
      · constructor
        · intro h t hok
          exact (key t).mp (h _ (registry.theory.normTerm_idempotent t) hok)
        · intro h t ht hok
          have := (key t).mpr (h t (by rwa [ht]))
          rwa [ht] at this
  | exM s x body ih =>
      intro tv iv
      have key : ∀ t, realF registry dt body ((nvOf registry.theory tv).set x
            (registry.theory.normTerm t)) iv ↔
          body.evalT registry.theory dt (tv.set x (registry.theory.normTerm t)) iv := by
        intro t; rw [nvOf_set]; exact ih _ _
      cases s <;> simp only [realF, NNFFormula.evalT, VarSort.ok]
      · constructor
        · rintro ⟨t, ht, h⟩
          exact ⟨t, trivial, (key t).mp (by rwa [ht])⟩
        · rintro ⟨t, _, h⟩
          exact ⟨_, registry.theory.normTerm_idempotent t, (key t).mpr h⟩
      · constructor
        · rintro ⟨t, ht, hok, h⟩
          exact ⟨t, by rwa [ht], (key t).mp (by rwa [ht])⟩
        · rintro ⟨t, hok, h⟩
          exact ⟨_, registry.theory.normTerm_idempotent t, hok, (key t).mpr h⟩
      · constructor
        · rintro ⟨t, ht, hok, h⟩
          exact ⟨t, by rwa [ht], (key t).mp (by rwa [ht])⟩
        · rintro ⟨t, hok, h⟩
          exact ⟨_, registry.theory.normTerm_idempotent t, hok, (key t).mpr h⟩

/-! ## Constraints and contexts -/

/-- **What a constraint says about the trace**, over a valuation of normal forms and the trace's
provider assignment `π`. -/
def realC (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (nv : Sig.TermValuation) (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat)) :
    Constraint Sig → Prop
  | .formula φ => realF registry dt φ nv iv
  | .frPremise n slot => LinPremAt dt (.Fr (realTerm registry.theory nv n)) (iv slot)
  | .factInState F slot => InState registry dt (realFact registry.theory nv F) (iv slot)
  | .premiseAt F slot => PremAt dt (realFact registry.theory nv F) (iv slot)
  | .termCondition (.isFresh p) => (realTerm registry.theory nv p).IsFresh
  | .termCondition (.isConst p) => (realTerm registry.theory nv p).IsConst
  | .conclusionAt F slot => ConcAt dt (realFact registry.theory nv F) (iv slot)
  | .node slot n =>
      NodeAt registry.theory dt n.rule
        (n.rule.rule.params.map fun x => (x, realTerm registry.theory nv (n.σ x))) (iv slot)
  | .edge s k t l => iv s < iv t ∧ EdgeAt dt π (iv s) k (iv t) l
  | .chain s k t l => iv s < iv t ∧ DeconPath dt π (iv s) k (iv t) l
  | .irreducible p => registry.theory.normTerm (p.eval nv) = p.eval nv
  | .irreducibleAC p => registry.theory.normTerm (p.eval nv) = registry.theory.acCanon (p.eval nv)

theorem realC_iff (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat))
    (c : Constraint Sig) :
    realC registry dt (nvOf registry.theory tv) iv π c ↔ c.holds registry dt tv iv π := by
  cases c with
  | formula φ => exact realF_iff registry dt φ tv iv
  | frPremise n slot =>
      simp only [realC, Constraint.holds, LinPremAt]
      rw [show GFact.Fr (realTerm registry.theory (nvOf registry.theory tv) n)
        = realFact registry.theory (nvOf registry.theory tv) (.Fr n) from rfl, realFact_eq]
  | factInState F slot => simp only [realC, Constraint.holds, InState, realFact_eq]
  | premiseAt F slot => simp only [realC, Constraint.holds, PremAt, realFact_eq]
  | termCondition c =>
      cases c <;> simp only [realC, Constraint.holds, GTermCondition.evalT, realTerm_eq]
  | conclusionAt F slot => simp only [realC, Constraint.holds, ConcAt, realFact_eq]
  | node slot n => simp only [realC, Constraint.holds, NodeAt, List.forall_mem_map, realTerm_eq]
  | edge s k t l =>
      simp only [realC, Constraint.holds, EdgeAt]
      exact ⟨fun ⟨hlt, hπ, f, hc, hp⟩ => ⟨f, hlt, hc, hp, hπ⟩,
        fun ⟨f, hlt, hc, hp, hπ⟩ => ⟨hlt, hπ, f, hc, hp⟩⟩
  | chain s k t l =>
      simp only [realC, Constraint.holds]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨h.lt, h⟩⟩
  | irreducible p => rfl
  | irreducibleAC p => rfl

/-- `realC c₁ → … → realC cₙ → goal`, for the context `[c₁, …, cₙ]`. -/
def RealImp (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (nv : Sig.TermValuation) (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat))
    (goal : Prop) : Ctx Sig → Prop
  | [] => goal
  | c :: cs => realC registry dt nv iv π c → RealImp registry dt nv iv π goal cs

theorem RealImp.elim {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {nv : Sig.TermValuation} {iv : TimeValuation} {goal : Prop} :
    ∀ {ctx : Ctx Sig}, RealImp registry dt nv iv π goal ctx →
      (∀ c ∈ ctx, realC registry dt nv iv π c) → goal
  | [], h, _ => h
  | c :: _, h, hall =>
      RealImp.elim (h (hall c (List.mem_cons_self ..)))
        fun d hd => hall d (List.mem_cons_of_mem _ hd)

/-- **The realization of a leaf, in one step.**  A context is realized on no trace `dt` as soon
as its constraints, read over every valuation of normal forms, every valuation of time points
and every provider assignment of the trace, are contradictory.  For every context: on a literal
one, each `realC cₖ` of the hypothesis unfolds by computation to a proposition about `nv`, `iv`,
`π` and `dt`. -/
theorem ctxRealized_elim {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig}
    (h : ∀ (nv : Sig.TermValuation) (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat)),
      Providers dt π → (∀ x, registry.theory.normTerm (nv x) = nv x) →
        RealImp registry dt nv iv π False ctx) :
    CtxRealized registry dt ctx → False := by
  rintro ⟨tv, iv, π, hπ, henv⟩
  exact (h (nvOf registry.theory tv) iv π hπ (nvOf_normal _ tv)).elim
    fun c hc => (realC_iff registry dt tv iv π c).mpr (henv c hc)

/-! ## What a node says of its step, fact by fact

A node says that the step at its slot fires its rule with its instance.  The translation lemmas
of `Lemmas.lean` are about the step's facts one by one: its rule (`RuleAt`), a fact in the state
before it (`InState`), a premise of it (`PremAt`), a fresh name it consumes (`LinPremAt`), a
conclusion of it (`ConcAt`).  The leaf tactics state these facts of every node of a leaf, as
hypotheses for `grind` (`looseOf`): its rule, each premise in the state and as a premise of the
step (an `Fr` premise as consumed), and, for a protocol rule, each conclusion.  A leaf is realized
item by item (`items`): every node as these facts, every edge and every chain followed by the
ordering of its two slots, every other constraint as itself, which is what the context's
constraints say on a valid trace (`itemsRealized_elim`). -/

/-- **A fact of a step a node records**, as the leaf tactics state it: the step fires a rule
(`rule`), has a fact in the state before it (`state`), takes a premise (`prem`), consumes a fresh
name (`fresh`), or concludes a fact (`conc`). -/
inductive Loose (Sig : GProtocolSignature) where
  | rule (r : GLawfulProtocolRule Sig) (slot : TimeMetaId)
  | state (F : GFactPattern Sig) (slot : TimeMetaId)
  | prem (F : GFactPattern Sig) (slot : TimeMetaId)
  | fresh (t : Sig.GTermPattern) (slot : TimeMetaId)
  | conc (F : GFactPattern Sig) (slot : TimeMetaId)

/-- **What a fact of a step says about the trace**, over a valuation of normal forms. -/
def Loose.real (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (nv : Sig.TermValuation) (iv : TimeValuation) : Loose Sig → Prop
  | .rule r slot => RuleAt dt r (iv slot)
  | .state F slot => InState registry dt (realFact registry.theory nv F) (iv slot)
  | .prem F slot => PremAt dt (realFact registry.theory nv F) (iv slot)
  | .fresh t slot => LinPremAt dt (.Fr (realTerm registry.theory nv t)) (iv slot)
  | .conc F slot => ConcAt dt (realFact registry.theory nv F) (iv slot)

/-- The facts of a node's premise `F` at `slot`: `F` in the state there, and `F` a premise of the
step (an `Fr` premise as consumed). -/
def loosePremise (slot : TimeMetaId) : GFactPattern Sig → List (Loose Sig)
  | .Fr t => [.state (.Fr t) slot, .fresh t slot]
  | F => [.state F slot, .prem F slot]

/-- **The facts of the step a node records** at `slot`: its rule, its premises (`loosePremise`),
and the conclusions of a protocol rule (`Node.recordedConclusions`), in that order. -/
def looseOf (n : Node Sig) (slot : TimeMetaId) : List (Loose Sig) :=
  .rule n.rule slot ::
    (n.premises.flatMap (loosePremise slot) ++ n.recordedConclusions.map (.conc · slot))

/-- **The facts of a node hold** on a valid trace, over the normal forms of the valuation that
realizes the node. -/
theorem looseOf_real {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {tv : Sig.TermValuation} {iv : TimeValuation}
    {slot : TimeMetaId} {n : Node Sig} (hn : (Constraint.node slot n).holds registry dt tv iv π) :
    ∀ l ∈ looseOf n slot, l.real registry dt (nvOf registry.theory tv) iv := by
  have hT : ∀ h, (dt[iv slot]'h).theory = registry.theory := fun h => registry.step_theory htr h
  obtain ⟨h, hrule, hag⟩ := hn
  obtain ⟨_, hsteps⟩ := htr
  obtain ⟨s₁, _, hpre, ht⟩ := hsteps.decompose h
  -- a premise of the rule, substituted, is a premise of the step, available before it
  have hprem : ∀ P ∈ n.rule.rule.premises,
      (P.subst n.σ).evalT registry.theory tv ∈ (dt[iv slot]'h).premise := by
    intro P hP
    rw [node_fact registry.theory hag P (Node.mem_params_of_premise hP), GStep.mem_premise,
      hrule, hT h]
    exact ⟨P, hP, rfl⟩
  have hconcl : ∀ C ∈ n.recordedConclusions, C ∈ n.conclusions := by
    intro C hC
    unfold Node.recordedConclusions at hC
    split at hC
    · simp at hC
    · exact hC
  intro l hl
  simp only [looseOf, Node.premises, List.flatMap_map, List.mem_cons, List.mem_append,
    List.mem_map, List.mem_flatMap] at hl
  rcases hl with rfl | ⟨P, hP, hl⟩ | ⟨C', hC', rfl⟩
  · exact ⟨h, hrule⟩
  · -- a premise: in the state before the step, and a premise of it
    have hmem := hprem P hP
    have hstate : InState registry dt ((P.subst n.σ).evalT registry.theory tv) (iv slot) :=
      ⟨s₁, hpre, ht.premise_avail _ hmem⟩
    cases P with
    | Fr p =>
        simp only [GFactPattern.subst, loosePremise, List.mem_cons, List.not_mem_nil,
          or_false] at hl
        rcases hl with rfl | rfl
        · simp only [Loose.real, realFact_eq]
          exact hstate
        · simp only [Loose.real, LinPremAt]
          rw [show GFact.Fr (realTerm registry.theory (nvOf registry.theory tv) (p.subst n.σ))
            = realFact registry.theory (nvOf registry.theory tv) (.Fr (p.subst n.σ)) from rfl,
            realFact_eq]
          refine ⟨h, Multiset.mem_filter.mpr ⟨hmem, ?_⟩⟩
          simp [GFactPattern.evalT, registry.theory.normFact_eq, GFactPattern.eval,
            GFact.mapTerms]
    | In _ | Out _ | KD _ | KU _ | ProtoFact _ _ =>
        simp only [GFactPattern.subst, loosePremise, List.mem_cons, List.not_mem_nil,
          or_false] at hl
        rcases hl with rfl | rfl
        · simp only [Loose.real, realFact_eq]
          exact hstate
        · simp only [Loose.real, PremAt, realFact_eq]
          exact ⟨h, hmem⟩
  · -- a recorded conclusion
    obtain ⟨C, hC, rfl⟩ := List.mem_map.mp (hconcl C' hC')
    refine ⟨h, ?_⟩
    rw [realFact_eq, node_fact registry.theory hag C (Node.mem_params_of_conclusion hC),
      GStep.mem_conclusion, hrule, hT h]
    exact ⟨C, hC, rfl⟩

/-- **An item of a leaf as the tactics realize it**: a constraint, or a fact of a node's step. -/
inductive Item (Sig : GProtocolSignature) where
  | con (c : Constraint Sig)
  | loose (l : Loose Sig)

/-- What an item says about the trace. -/
def Item.real (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (nv : Sig.TermValuation) (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat)) :
    Item Sig → Prop
  | .con c => realC registry dt nv iv π c
  | .loose l => l.real registry dt nv iv

/-- **A leaf, item by item**: every node as the facts of its step (`looseOf`), every edge and
every chain followed by the ordering of its two slots, every other constraint as itself; a
context without nodes, constraint by constraint. -/
def items (ctx : Ctx Sig) : List (Item Sig) :=
  if ctx.any Constraint.isNode then
    ctx.flatMap fun c => match c with
      | .node s n => (looseOf n s).map .loose
      | .edge s k t l => [.con (.edge s k t l), .con (.ltIdx s t)]
      | .chain s k t l => [.con (.chain s k t l), .con (.ltIdx s t)]
      | c => [.con c]
  else ctx.map .con

/-- `x₁.real → … → xₙ.real → goal`, for the items `[x₁, …, xₙ]`. -/
def ItemImp (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (nv : Sig.TermValuation) (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat))
    (goal : Prop) : List (Item Sig) → Prop
  | [] => goal
  | x :: xs => x.real registry dt nv iv π → ItemImp registry dt nv iv π goal xs

theorem ItemImp.elim {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {nv : Sig.TermValuation} {iv : TimeValuation} {goal : Prop} :
    ∀ {xs : List (Item Sig)}, ItemImp registry dt nv iv π goal xs →
      (∀ x ∈ xs, x.real registry dt nv iv π) → goal
  | [], h, _ => h
  | x :: _, h, hall =>
      ItemImp.elim (h (hall x (List.mem_cons_self ..)))
        fun d hd => hall d (List.mem_cons_of_mem _ hd)

/-- **The realization of a leaf item by item**, on a valid trace: a context is realized on no
trace `dt` as soon as its items (`items`), read over every valuation of normal forms, every
valuation of time points and every provider assignment of the trace, are contradictory.  Every
constraint of the context holds, every fact of a node's step does (`looseOf_real`), and so does
the ordering of every edge and every chain (`edge_lt`, `chain_lt`). -/
theorem itemsRealized_elim {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) {ctx : Ctx Sig}
    (h : ∀ (nv : Sig.TermValuation) (iv : TimeValuation) (π : Nat → Nat → Option (Nat × Nat)),
      Providers dt π → (∀ x, registry.theory.normTerm (nv x) = nv x) →
        ItemImp registry dt nv iv π False (items ctx)) :
    CtxRealized registry dt ctx → False := by
  rintro ⟨tv, iv, π, hπ, henv⟩
  have hcon : ∀ c ∈ ctx, (Item.con c).real registry dt (nvOf registry.theory tv) iv π :=
    fun c hc => (realC_iff registry dt tv iv π c).mpr (henv c hc)
  refine (h (nvOf registry.theory tv) iv π hπ (nvOf_normal _ tv)).elim fun x hx => ?_
  unfold items at hx
  split at hx
  · obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp hx
    cases c with
    | node s n =>
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        exact looseOf_real htr (henv _ hc) l hl
    | edge s k t l =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hcon _ hc
        · exact (realC_iff registry dt tv iv π _).mpr (edge_lt (henv _ hc))
    | chain s k t l =>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hcon _ hc
        · exact (realC_iff registry dt tv iv π _).mpr (chain_lt (henv _ hc))
    | formula _ | frPremise _ _ | factInState _ _ | premiseAt _ _ | termCondition _
    | conclusionAt _ _ | irreducible _ | irreducibleAC _ =>
        rw [List.mem_singleton.mp hx]
        exact hcon _ hc
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact hcon c hc

/-- **A leaf from a part of it.**  A context realized on a trace realizes every sublist of it: a
leaf is refuted by refuting the constraints of it that its contradiction is among.  `certify`
closes a leaf in Lean's context so, from its constraints without the facts in states and the
premises and conclusions of steps, which no closer reads, when the closer that judged the leaf
closed closes them too. -/
theorem ctxRealized_sublist {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {sub ctx : Ctx Sig} (h : sub.Sublist ctx) :
    CtxRealized registry dt ctx → CtxRealized registry dt sub :=
  fun ⟨tv, iv, π, hπ, hc⟩ => ⟨tv, iv, π, hπ, fun c hm => hc c (h.subset hm)⟩

end Tamalean.Core.Refutation.Leaf
