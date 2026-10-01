import TamaleanEngine.Proof.Constraints.OpenEquality
import TamaleanCore.Proof.Constraints.ConstraintSound
import TamaleanCore.Prelude.PortedTactics

/-!
# Equalities between open terms: the proofs

The soundness of the closer for an equality between open terms modulo the theory, with its examples.
The code they are about is in `OpenEquality.lean`.
-/

namespace TamaleanCore.Refutation.Checker

open TamaleanCore

variable {Sig : GProtocolSignature}

/-! ## Normalized evaluation is a congruence -/

/-- Pointwise equal normal forms of the valuation give equal normal forms of the
evaluated pattern. -/
theorem normEval_congr (T : GTheory Sig) {tv₁ tv₂ : Sig.TermValuation} :
    ∀ p : Sig.GTermPattern,
      (∀ id ∈ p.metas, T.normTerm (tv₁ id) = T.normTerm (tv₂ id)) →
        T.normTerm (p.eval tv₁) = T.normTerm (p.eval tv₂) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id =>
      intro h
      exact h id (by simp)
  | concrete _ =>
      intro _
      rfl
  | func f args ih =>
      intro h
      simp only [GTermPattern.eval_func]
      apply T.normFunc_congr
      simp only [List.map_map]
      exact List.map_congr_left (fun q hq =>
        ih q hq (fun id hid => h id (by
          simp only [GTermPattern.metas_func, List.mem_flatMap]
          exact ⟨q, hq, hid⟩)))

/-! ## 1. Equations, split along argument-wise heads -/

private theorem map_eq_zip {α β : Type _} (g : α → β) : ∀ {as bs : List α},
    as.map g = bs.map g → ∀ {x y}, (x, y) ∈ as.zip bs → g x = g y
  | [], _, _, _, _, hm => by simp at hm
  | _ :: _, [], h, _, _, _ => by simp at h
  | a :: as, b :: bs, h, x, y, hm => by
      simp only [List.map_cons, List.cons.injEq] at h
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hm
      rcases hm with ⟨rfl, rfl⟩ | hm
      · exact h.1
      · exact map_eq_zip g h.2 hm

/-- Every split equation holds whenever the original does. -/
theorem alignArgwise_sound (T : GTheory Sig) (tv : Sig.TermValuation) :
    ∀ n (l r : Sig.GTermPattern), T.normTerm (l.eval tv) = T.normTerm (r.eval tv) →
      ∀ p ∈ alignArgwise T.argwise n l r,
        T.normTerm (p.1.eval tv) = T.normTerm (p.2.eval tv) := by
  intro n
  induction n with
  | zero =>
      intro l r h p hp
      simp only [alignArgwise, List.mem_singleton] at hp
      subst hp
      exact h
  | succ n ih =>
      intro l r h p hp
      simp only [alignArgwise, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact h
      · split at hp
        · rename_i f as g bs
          split_ifs at hp with hc
          · obtain ⟨rfl, hop, _⟩ := hc
            rw [List.mem_flatMap] at hp
            obtain ⟨⟨x, y⟩, hxy, hp⟩ := hp
            apply ih x y _ p hp
            simp only [GTermPattern.eval_func] at h
            rw [T.argwise_sound f hop, T.argwise_sound f hop] at h
            simp only [GTerm.func.injEq, true_and, List.map_map] at h
            exact map_eq_zip _ h hxy
          · simp at hp
        · simp at hp

theorem ctxEqPairs_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∀ p ∈ ctxEqPairs registry.theory ctx,
      registry.theory.normTerm (p.1.eval tv) = registry.theory.normTerm (p.2.eval tv) := by
  intro p hp
  simp only [ctxEqPairs, List.mem_flatMap] at hp
  obtain ⟨c, hc, hp⟩ := hp
  split at hp
  · rename_i a b
    have := henv _ hc
    simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq] at this
    exact alignArgwise_sound registry.theory tv alignDepth a b this p hp
  · simp at hp

/-! ## 2. Definitions, and substituting them

Each metavariable gets at most one definition.  Equations are read oldest first, so an
equation added later never displaces a definition already in use: adding a constraint to a
context can only add definitions.  An equation between two metavariables points the
undefined one at the defined one, and a definition whose right-hand side, resolved with the
definitions accepted so far, mentions the metavariable itself is skipped, so the accepted
definitions never form a cycle and substituting them cannot blow up.  Skipping a
definition is always sound: each accepted one still holds on its own. -/

theorem orientWith_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    (defs : List (TermMetaId × Sig.GTermPattern)) {p : Sig.GTermPattern × Sig.GTermPattern}
    (hp : T.normTerm (p.1.eval tv) = T.normTerm (p.2.eval tv))
    {d : TermMetaId × Sig.GTermPattern} (hd : orientWith defs p = some d) :
    T.normTerm (tv d.1) = T.normTerm (d.2.eval tv) := by
  obtain ⟨l, r⟩ := p
  cases l with
  | metaVar a =>
      cases r with
      | metaVar b =>
          simp only [orientWith] at hd
          split_ifs at hd <;>
            first
            | (simp at hd; done)
            | (cases hd; simpa using hp)
            | (cases hd; simpa using hp.symm)
      | concrete t => simp only [orientWith, Option.some.injEq] at hd; subst hd; simpa using hp
      | func f as => simp only [orientWith, Option.some.injEq] at hd; subst hd; simpa using hp
  | concrete t =>
      cases r with
      | metaVar b =>
          simp only [orientWith, Option.some.injEq] at hd; subst hd; simpa using hp.symm
      | concrete _ => simp [orientWith] at hd
      | func _ _ => simp [orientWith] at hd
  | func f as =>
      cases r with
      | metaVar b =>
          simp only [orientWith, Option.some.injEq] at hd; subst hd; simpa using hp.symm
      | concrete _ => simp [orientWith] at hd
      | func _ _ => simp [orientWith] at hd

theorem addDef_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv))
    {p : Sig.GTermPattern × Sig.GTermPattern}
    (hp : T.normTerm (p.1.eval tv) = T.normTerm (p.2.eval tv)) :
    ∀ d ∈ addDef defs p, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv) := by
  intro d hd
  unfold addDef at hd
  split at hd
  · exact hdefs d hd
  · rename_i d' hor
    split_ifs at hd
    · exact hdefs d hd
    · rcases List.mem_cons.mp hd with rfl | hd
      · exact orientWith_sound T tv defs hp hor
      · exact hdefs d hd

private theorem foldl_addDef_sound (T : GTheory Sig) (tv : Sig.TermValuation) :
    ∀ (ps : List (Sig.GTermPattern × Sig.GTermPattern))
      (defs : List (TermMetaId × Sig.GTermPattern)),
      (∀ p ∈ ps, T.normTerm (p.1.eval tv) = T.normTerm (p.2.eval tv)) →
      (∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) →
      ∀ d ∈ ps.foldl addDef defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)
  | [], _, _, hdefs => hdefs
  | p :: ps, defs, hps, hdefs =>
      foldl_addDef_sound T tv ps (addDef defs p) (fun q hq => hps q (List.mem_cons_of_mem _ hq))
        (addDef_sound T tv hdefs (hps p (List.mem_cons_self ..)))

theorem ctxDefs_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∀ d ∈ ctxDefs registry.theory ctx,
      registry.theory.normTerm (tv d.1) = registry.theory.normTerm (d.2.eval tv) :=
  foldl_addDef_sound registry.theory tv _ []
    (fun p hp => ctxEqPairs_sound registry henv p (List.mem_reverse.mp hp)) (by simp)

/-- Substituting definitions that hold modulo the theory preserves normalized evaluation. -/
theorem resolveN_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) :
    ∀ n (p : Sig.GTermPattern),
      T.normTerm ((resolveN defs n p).eval tv) = T.normTerm (p.eval tv) := by
  intro n
  induction n with
  | zero => intro p; rfl
  | succ n ih =>
      intro p
      simp only [resolveN]
      split
      · rfl
      rw [ih, GTermPattern.eval_subst]
      apply normEval_congr
      intro id _
      unfold defsSubst
      split
      · rename_i d hfind
        have hmem := List.mem_of_find?_eq_some hfind
        have hid : d.1 = id := by simpa using List.find?_some hfind
        rw [← hid]
        exact (hdefs d hmem).symm
      · rfl

theorem closeUnderDefs_sound (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) (n : Nat)
    (P : Sig.GTerm → Prop) (hP : ∀ a b, T.normTerm a = T.normTerm b → P a → P b)
    {ms : List TermMetaId} (hms : ∀ m ∈ ms, P (tv m)) :
    ∀ m ∈ closeUnderDefs defs n ms, P (tv m) := by
  intro m hm
  simp only [closeUnderDefs, List.mem_append, List.mem_filterMap] at hm
  rcases hm with hm | ⟨m0, hm0, hres⟩
  · exact hms m hm
  · split at hres
    · rename_i m' hr
      cases hres
      have h := resolveN_sound T tv hdefs n (.metaVar m0)
      rw [hr] at h
      simp only [GTermPattern.eval_metaVar] at h
      exact hP _ _ h.symm (hms m0 hm0)
    · simp at hres

/-! ## 3. Comparing open terms modulo the theory -/

/-- **Soundness.**  Under the carrier's open-comparison law, patterns the test identifies
have equal normalized evaluations at every valuation. -/
theorem openEq_sound (T : GTheory Sig) (hs : T.openSubst = true) {p q : Sig.GTermPattern}
    (h : openEq T p q = true) (tv : Sig.TermValuation) :
    T.normTerm (p.eval tv) = T.normTerm (q.eval tv) := by
  simp only [openEq, decide_eq_true_eq] at h
  have hp := GTermPattern.freshBelow_of_freshCeil_le p (Nat.le_max_left p.freshCeil q.freshCeil)
  have hq := GTermPattern.freshBelow_of_freshCeil_le q (Nat.le_max_right p.freshCeil q.freshCeil)
  have := T.openSubst_sound hs
    (fun n => if max p.freshCeil q.freshCeil ≤ n then tv ⟨n - max p.freshCeil q.freshCeil⟩
      else .fresh n) _ _ h
  rwa [GTermPattern.encodeMetas_substFresh _ tv p hp,
    GTermPattern.encodeMetas_substFresh _ tv q hq] at this

/-! ## 4. Comparing actions -/

private theorem map_eq_of_zip {α β : Type _} (f g : α → β) : ∀ {as bs : List α},
    as.length = bs.length → (∀ ab ∈ as.zip bs, f ab.1 = g ab.2) → as.map f = bs.map g
  | [], [], _, _ => rfl
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl
  | a :: as, b :: bs, hl, h => by
      simp only [List.map_cons, List.cons.injEq]
      exact ⟨h (a, b) (by simp), map_eq_of_zip f g (by simpa using hl)
        (fun ab hab => h ab (by simp [hab]))⟩

theorem actOpenEq_sound (T : GTheory Sig) (hs : T.openSubst = true) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) {n : Nat}
    {A B : GActionPattern Sig} (h : actOpenEq T defs n A B = true) :
    A.evalT T tv = B.evalT T tv := by
  have harg : ∀ {a b : Sig.GTermPattern},
      openEq T (resolveN defs n a) (resolveN defs n b) = true →
        T.normTerm (a.eval tv) = T.normTerm (b.eval tv) := by
    intro a b hab
    have := openEq_sound T hs hab tv
    rwa [resolveN_sound T tv hdefs, resolveN_sound T tv hdefs] at this
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A <;> cases B <;> simp only [actOpenEq, reduceCtorEq] at h
  case Fresh.Fresh a b => simp [GActionPattern.eval, GAction.mapTerms, harg h]
  case K.K a b => simp [GActionPattern.eval, GAction.mapTerms, harg h]
  case KU.KU a b => simp [GActionPattern.eval, GAction.mapTerms, harg h]
  case ProtoAction.ProtoAction x as y bs =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨rfl, hlen⟩, hall⟩ := h
    simp only [GActionPattern.eval, GAction.mapTerms, List.map_map, GAction.ProtoAction.injEq,
      true_and]
    exact map_eq_of_zip _ _ hlen (fun ab hab => harg (hall ab hab))

/-! ## 5. The closer

The closer first collects the few constraints it can use: observed actions, time-universal
negative actions, negated actions, and negated equations.  Only when some observed action
meets a negative action with the same head, or a negated equation is present, does it
read the context's equations and compare modulo the theory.  Leaves that cannot close this
way (the common case during search) therefore cost four linear scans, not a pairwise one
over the whole context. -/

/-- **Soundness.**  A context the open-equality closer accepts has no realization. -/
theorem openContra_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : openContra registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, henv⟩ := hreal
  simp only [openContra, Bool.and_eq_true] at hchk
  obtain ⟨⟨-, hs⟩, hchk⟩ := hchk
  have hdefs := ctxDefs_sound registry henv
  simp only [openContraWith, Bool.or_eq_true, List.any_eq_true] at hchk
  rcases hchk with
    (⟨o, ho, Aneg, hAneg, hact⟩ | ⟨o, ho, ng, hng, hpair⟩) | ⟨ab, hab, heq⟩
  · -- observed action against a time-universal negative action
    simp only [obsActions, List.mem_filterMap] at ho
    obtain ⟨c, hc, hco⟩ := ho
    simp only [univNegActions, List.mem_filterMap] at hAneg
    obtain ⟨d, hd, hdA⟩ := hAneg
    split at hco
    · rename_i A s
      cases hco
      split at hdA
      · rename_i bound B slot
        split_ifs at hdA with hslot
        cases hdA
        subst hslot
        have hobs := henv _ hc
        have hneg := henv _ hd
        simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hobs hneg
        apply hneg (iv s)
        rw [← actOpenEq_sound registry.theory hs tv hdefs hact]
        simpa [TimeValuation.set] using hobs
      · simp at hdA
    · simp at hco
  · -- an action and its negation at one slot
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
    obtain ⟨hslot, hact⟩ := hpair
    simp only [obsActions, List.mem_filterMap] at ho
    obtain ⟨c, hc, hco⟩ := ho
    simp only [negActions, List.mem_filterMap] at hng
    obtain ⟨d, hd, hdB⟩ := hng
    split at hco
    · rename_i A s
      cases hco
      split at hdB
      · rename_i B s'
        cases hdB
        simp only at hslot
        subst hslot
        have hpos := henv _ hc
        have hneg := henv _ hd
        simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hpos hneg
        rw [← actOpenEq_sound registry.theory hs tv hdefs hact] at hneg
        exact hneg hpos
      · simp at hdB
    · simp at hco
  · -- a negated equation between equal terms
    simp only [negEqs, List.mem_filterMap] at hab
    obtain ⟨c, hc, hcab⟩ := hab
    split at hcab
    · rename_i a b
      cases hcab
      have hneq := henv _ hc
      simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq] at hneq
      apply hneq
      have := openEq_sound registry.theory hs heq tv
      rwa [resolveN_sound registry.theory tv hdefs, resolveN_sound registry.theory tv hdefs] at this
    · simp at hcab

/-! ## Evidence: the closer substitutes equations and reads the theory

One binary tower symbol `exp`, one argument-wise pairing, and one action `Run`: the
smallest signature on which the DH agreement contradiction can be stated.  Under the
exponent-tower carrier (`AC.towerSpec₁ .exp`, the DH commutation fragment) Alice's and
Bob's key spellings `(g^x)^y` and `(g^y)^x` coincide; under the free theory they do not. -/

namespace OpenEqualityDemo

inductive Fun | exp | pair
  deriving DecidableEq

inductive Act | run
  deriving DecidableEq

def sig : GProtocolSignature where
  FunSym := Fun
  funArity | .exp => 2 | .pair => 2
  funName | .exp => "exp" | .pair => "pair"
  funSymbols := [.exp, .pair]
  FactSym := Empty
  ActionSym := Act
  factArity := fun f => f.elim
  actionArity | .run => 1
  persistent := fun f => f.elim
  factName := fun f => f.elim
  actionName | .run => "Run"

private abbrev P := sig.GTermPattern

private def mv (i : Nat) : P := .metaVar ⟨i⟩

private def g : P := .concrete (.const "g")

private def ex (s t : P) : P := .func .exp [s, t]

private def pr (s t : P) : P := .func .pair [s, t]

private def run (t : P) : GActionPattern sig := .ProtoAction .run [t]

private def never (t : P) : Constraint sig :=
  .formula (.allT ⟨9⟩ (.atom false (.action (run t) ⟨9⟩)))

def freeReg : GRuleRegistry sig := { rules := [] }

def towerReg : GRuleRegistry sig :=
  { rules := [], theory := GTheory.ofACSpec (AC.towerSpec₁ .exp) }

/-- Bob logs `Run((g^x)^y)`; the negated property says no `Run((g^y)^x)` ever happens. -/
def keysCtx : Ctx sig :=
  [.observed (run (ex (ex g (mv 0)) (mv 1))) ⟨0⟩, never (ex (ex g (mv 1)) (mv 0))]

/-- The same, with the shares retained as an equation between pairs, as producer and
action-origin reductions leave them: `⟨X, Y⟩ = ⟨g^x, g^y⟩`, `Run(X^y)`, never `Run(Y^x)`. -/
def sharesCtx : Ctx sig :=
  [Constraint.eqTerm (pr (mv 2) (mv 3)) (pr (ex g (mv 0)) (ex g (mv 1))),
   .observed (run (ex (mv 2) (mv 1))) ⟨0⟩, never (ex (mv 3) (mv 0))]

/-- A negated equation between the two spellings. -/
def neqCtx : Ctx sig :=
  [.formula (.atom false (.mEq (ex (ex g (mv 0)) (mv 1)) (ex (ex g (mv 1)) (mv 0))))]

/-- Satisfiable: `(g^x)^y` against `(g^x)^x` differ whenever `x ≠ y`. -/
def distinctCtx : Ctx sig :=
  [.observed (run (ex (ex g (mv 0)) (mv 1))) ⟨0⟩, never (ex (ex g (mv 0)) (mv 0))]

example : openContra towerReg keysCtx = true := by decide

example : openContra towerReg sharesCtx = true := by decide

example : openContra towerReg neqCtx = true := by decide

example : openContra towerReg distinctCtx = false := by decide

/-- Under the free theory the two spellings are different terms. -/
example : openContra freeReg keysCtx = false := by decide

example : openContra freeReg sharesCtx = false := by decide

/-- Substitution alone, under the free theory: `X = g^x`, `Run(X)`, never `Run(g^x)`. -/
example : openContra freeReg
    [Constraint.eqTerm (mv 2) (ex g (mv 0)), .observed (run (mv 2)) ⟨0⟩,
      never (ex g (mv 0))] = true := by decide

/-- A newer alias `?1 = ?2` does not displace the older definition `?2 = g^?0`: the alias
points `?1` at `?2` instead, so `Run(?1)` still meets `never Run(g^?0)`. -/
example : openContra freeReg
    [Constraint.eqTerm (mv 1) (mv 2), Constraint.eqTerm (mv 2) (ex g (mv 0)),
      .observed (run (mv 1)) ⟨0⟩, never (ex g (mv 0))] = true := by decide

/-- A self-referential equation is not used as a definition (substituting it would double
the term every round); the closer declines quickly. -/
example : openContra freeReg
    [Constraint.eqTerm (mv 0) (pr (mv 0) (mv 0)), .observed (run (mv 0)) ⟨0⟩, never g]
      = false := by
  decide

end OpenEqualityDemo

end TamaleanCore.Refutation.Checker
