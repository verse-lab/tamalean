import TamaleanCore.Proof.Constraints.AtomDistinct

/-!
# Closing a branch on an action that happens before a time the property rules out

Properties such as `forward_secrecy` negate to time-guarded universals:
`¬(∃ #j. Corrupt(B) @ #j ∧ #j < #i)` becomes `∀ #j. ¬Corrupt(B) @ #j ∨ ¬(#j < #i)`.
Such a universal is contradicted by an observed `Corrupt(B') @ #s`, with `B'` equal to `B`
modulo the theory, when the context orders `#s` strictly before `#i`.

`before ctx s i` decides that ordering from the context's `#a < #b` and `#a = #b` atoms, and
from its statements that no step lies strictly between two slots (`Constraint.adjacent`, which
`kuFact` records): with nothing between `#a` and `#b`, every `#x < #b` is at or before `#a`,
and every `#y > #a` at or after `#b`.  It closes the set of slots reachable from `#s` (at or
after it, and strictly after it) under those relations, a bounded number of rounds.
`timeGuardClash` is the leaf closer; it compares the actions as `openContra` does (equations
substituted, open terms modulo the theory).

The same ordering refutes a negated ordering atom `¬(#a < #b)` directly (`orderClash`): an
ordering property such as `… ==> #j < #i` negates to `¬(#j < #i)`, and a branch whose steps
order `#j` before `#i` — through a producer edge and a slot equation, say — is closed.  Tamarin
keeps the negated atom as the guarded formula `∀. #j < #i ⇒ ⊥` (`gnotAtom` in
`Theory.Constraint.System.Guarded`) and closes the branch once its ordering implies the guard.
-/

namespace TamaleanCore.Refutation.Checker

open TamaleanCore

variable {Sig : GProtocolSignature}

/-! ## Ordering, read off the context -/

/-- The context's `#a < #b` atoms. -/
def ltEdges (ctx : Ctx Sig) : List (TimeMetaId × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.tLt a b)) => some (a, b)
    | _ => none

/-- The context's `#a = #b` atoms. -/
def eqEdges (ctx : Ctx Sig) : List (TimeMetaId × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .formula (.atom true (.tEq a b)) => some (a, b)
    | _ => none

/-- The context's statements that no step lies strictly between `#a` and `#b`
(`Constraint.adjacent`, which `kuFact` records), as the pairs `(a, b)`. -/
def adjEdges (ctx : Ctx Sig) : List (TimeMetaId × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .formula (.allT k (.or (.atom false (.tLt a k')) (.atom false (.tLt k'' b)))) =>
        if k' = k ∧ k'' = k ∧ a ≠ k ∧ b ≠ k then some (a, b) else none
    | _ => none

/-- The `#x ≤ #y` that adjacencies give with the `#a < #b` atoms `lts`: with nothing strictly
between `#a` and `#b`, every `#x < #b` is at or before `#a`, and every `#y > #a` at or after
`#b`. -/
def leEdges (lts adjs : List (TimeMetaId × TimeMetaId)) : List (TimeMetaId × TimeMetaId) :=
  adjs.flatMap fun (a, b) =>
    (lts.filterMap fun (x, y) => if y = b ∧ x ≠ a then some (x, a) else none)
      ++ lts.filterMap fun (x, y) => if x = a ∧ y ≠ b then some (b, y) else none

/-- One round: from the slots known at-or-after (`le`) and strictly after (`lt`) the start,
follow every edge once (`#a < #b`, `#a = #b`, `#a ≤ #b`), keeping only slots not known yet. -/
def reachStep (lts eqs les : List (TimeMetaId × TimeMetaId))
    (le lt : List TimeMetaId) : List TimeMetaId × List TimeMetaId :=
  let addLe := ((eqs.filterMap fun e => if le.contains e.1 then some e.2 else none)
    ++ (eqs.filterMap fun e => if le.contains e.2 then some e.1 else none)
    ++ (les.filterMap fun e => if le.contains e.1 then some e.2 else none)).filter
      fun x => !le.contains x
  let addLt :=
    ((lts.filterMap fun e => if le.contains e.1 || lt.contains e.1 then some e.2 else none)
    ++ (eqs.filterMap fun e => if lt.contains e.1 then some e.2 else none)
    ++ (eqs.filterMap fun e => if lt.contains e.2 then some e.1 else none)
    ++ (les.filterMap fun e => if lt.contains e.1 then some e.2 else none)).filter
      fun x => !lt.contains x
  (le ++ addLe, lt ++ addLt)

/-- Rounds of `reachStep`, at most `n`, stopping once a round adds nothing. -/
def reachN (lts eqs les : List (TimeMetaId × TimeMetaId)) :
    Nat → List TimeMetaId × List TimeMetaId → List TimeMetaId × List TimeMetaId
  | 0, st => st
  | n + 1, st =>
      let st' := reachStep lts eqs les st.1 st.2
      if st'.1.length = st.1.length ∧ st'.2.length = st.2.length then st
      else reachN lts eqs les n st'

/-- `#s` is strictly before `#i` by the context's ordering atoms and adjacencies. -/
def before (ctx : Ctx Sig) (s i : TimeMetaId) : Bool :=
  let lts := ltEdges ctx
  let eqs := eqEdges ctx
  let les := leEdges lts (adjEdges ctx)
  (reachN lts eqs les (lts.length + eqs.length + les.length + 1) ([s], [])).2.contains i

theorem reachStep_sound {lts eqs les : List (TimeMetaId × TimeMetaId)} {iv : TimeValuation}
    {s : TimeMetaId}
    (hlt : ∀ e ∈ lts, iv e.1 < iv e.2) (heq : ∀ e ∈ eqs, iv e.1 = iv e.2)
    (hles : ∀ e ∈ les, iv e.1 ≤ iv e.2)
    {le lt : List TimeMetaId} (hle : ∀ x ∈ le, iv s ≤ iv x) (hlt' : ∀ x ∈ lt, iv s < iv x) :
    (∀ x ∈ (reachStep lts eqs les le lt).1, iv s ≤ iv x) ∧
      (∀ x ∈ (reachStep lts eqs les le lt).2, iv s < iv x) := by
  constructor
  · intro x hx
    simp only [reachStep, List.mem_append, List.mem_filter, List.mem_filterMap] at hx
    rcases hx with hx | ⟨((⟨e, he, hex⟩ | ⟨e, he, hex⟩) | ⟨e, he, hex⟩), -⟩
    · exact hle x hx
    · split at hex
      · rename_i hc; cases hex
        have := hle e.1 (List.contains_iff_mem.mp hc); rw [← heq e he]; exact this
      · simp at hex
    · split at hex
      · rename_i hc; cases hex
        have := hle e.2 (List.contains_iff_mem.mp hc); rw [heq e he]; exact this
      · simp at hex
    · split at hex
      · rename_i hc; cases hex
        exact Nat.le_trans (hle e.1 (List.contains_iff_mem.mp hc)) (hles e he)
      · simp at hex
  · intro x hx
    simp only [reachStep, List.mem_append, List.mem_filter, List.mem_filterMap] at hx
    rcases hx with hx | ⟨(((⟨e, he, hex⟩ | ⟨e, he, hex⟩) | ⟨e, he, hex⟩) | ⟨e, he, hex⟩), -⟩
    · exact hlt' x hx
    · split at hex
      · rename_i hc; cases hex
        simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
        rcases hc with hc | hc
        · exact Nat.lt_of_le_of_lt (hle e.1 hc) (hlt e he)
        · exact Nat.lt_trans (hlt' e.1 hc) (hlt e he)
      · simp at hex
    · split at hex
      · rename_i hc; cases hex
        have := hlt' e.1 (List.contains_iff_mem.mp hc); rw [← heq e he]; exact this
      · simp at hex
    · split at hex
      · rename_i hc; cases hex
        have := hlt' e.2 (List.contains_iff_mem.mp hc); rw [heq e he]; exact this
      · simp at hex
    · split at hex
      · rename_i hc; cases hex
        exact Nat.lt_of_lt_of_le (hlt' e.1 (List.contains_iff_mem.mp hc)) (hles e he)
      · simp at hex

theorem reachN_sound {lts eqs les : List (TimeMetaId × TimeMetaId)} {iv : TimeValuation}
    {s : TimeMetaId}
    (hlt : ∀ e ∈ lts, iv e.1 < iv e.2) (heq : ∀ e ∈ eqs, iv e.1 = iv e.2)
    (hles : ∀ e ∈ les, iv e.1 ≤ iv e.2) :
    ∀ n (st : List TimeMetaId × List TimeMetaId),
      (∀ x ∈ st.1, iv s ≤ iv x) → (∀ x ∈ st.2, iv s < iv x) →
      (∀ x ∈ (reachN lts eqs les n st).1, iv s ≤ iv x) ∧
        (∀ x ∈ (reachN lts eqs les n st).2, iv s < iv x) := by
  intro n
  induction n with
  | zero => intro st hle hlt'; exact ⟨hle, hlt'⟩
  | succ n ih =>
      intro st hle hlt'
      simp only [reachN]
      split
      · exact ⟨hle, hlt'⟩
      · obtain ⟨h1, h2⟩ := reachStep_sound hlt heq hles hle hlt'
        exact ih _ h1 h2

theorem ltEdges_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) : ∀ e ∈ ltEdges ctx, iv e.1 < iv e.2 := by
  intro e he
  simp only [ltEdges, List.mem_filterMap] at he
  obtain ⟨c, hc, hce⟩ := he
  split at hce
  · cases hce
    simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using henv _ hc
  · simp at hce

theorem adjEdges_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∀ e ∈ adjEdges ctx, ∀ k, ¬ (iv e.1 < k ∧ k < iv e.2) := by
  intro e he k hk
  simp only [adjEdges, List.mem_filterMap] at he
  obtain ⟨c, hc, hce⟩ := he
  split at hce
  · rename_i k₀ a k' k'' b
    split_ifs at hce with hg
    obtain ⟨rfl, rfl, hak, hbk⟩ := hg
    cases hce
    have hholds := henv _ hc
    simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hholds
    have := hholds k
    simp only [TimeValuation.set, hak, hbk, ↓reduceIte] at this
    simp only at hk
    omega
  · simp at hce

theorem leEdges_sound {lts adjs : List (TimeMetaId × TimeMetaId)} {iv : TimeValuation}
    (hlt : ∀ e ∈ lts, iv e.1 < iv e.2) (hadj : ∀ e ∈ adjs, ∀ k, ¬ (iv e.1 < k ∧ k < iv e.2)) :
    ∀ e ∈ leEdges lts adjs, iv e.1 ≤ iv e.2 := by
  intro e he
  simp only [leEdges, List.mem_flatMap, List.mem_append, List.mem_filterMap] at he
  obtain ⟨⟨a, b⟩, hab, (⟨⟨x, y⟩, hxy, hsome⟩ | ⟨⟨x, y⟩, hxy, hsome⟩)⟩ := he
  · split_ifs at hsome with hg
    cases hsome
    obtain ⟨rfl, -⟩ := hg
    have h1 := hlt _ hxy
    have h2 := hadj _ hab (iv x)
    simp only at h1 h2 ⊢
    omega
  · split_ifs at hsome with hg
    cases hsome
    obtain ⟨rfl, -⟩ := hg
    have h1 := hlt _ hxy
    have h2 := hadj _ hab (iv y)
    simp only at h1 h2 ⊢
    omega

/-- **Soundness of `before`.** -/
theorem before_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {s i : TimeMetaId}
    (h : before ctx s i = true) : iv s < iv i := by
  have heq : ∀ e ∈ eqEdges ctx, iv e.1 = iv e.2 := by
    intro e he
    simp only [eqEdges, List.mem_filterMap] at he
    obtain ⟨c, hc, hce⟩ := he
    split at hce
    · cases hce
      simpa [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] using henv _ hc
    · simp at hce
  simp only [before, List.contains_iff_mem] at h
  have hlt := ltEdges_sound registry henv
  exact (reachN_sound hlt heq (leEdges_sound hlt (adjEdges_sound registry henv)) _ _
    (by simp) (by simp)).2 i h

/-! ## The closer -/

/-- A time-guarded universal negative action `∀ #j. ¬A @ #j ∨ ¬(#j < #i)` (either disjunct
order), as the action and the bound `#i`. -/
def timeGuards (ctx : Ctx Sig) : List (GActionPattern Sig × TimeMetaId) :=
  ctx.filterMap fun c => match c with
    | .formula (.allT j (.or (.atom false (.action A j')) (.atom false (.tLt j'' i)))) =>
        if j' = j ∧ j'' = j ∧ i ≠ j then some (A, i) else none
    | .formula (.allT j (.or (.atom false (.tLt j'' i)) (.atom false (.action A j')))) =>
        if j' = j ∧ j'' = j ∧ i ≠ j then some (A, i) else none
    | _ => none

theorem timeGuards_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {tv : Sig.TermValuation} {iv : TimeValuation} {ctx : Ctx Sig}
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) {A : GActionPattern Sig} {i : TimeMetaId}
    (h : (A, i) ∈ timeGuards ctx) :
    ∀ k, k < iv i → ¬ dt.actionAtIdx (A.evalT registry.theory tv) k := by
  intro k hk hobs
  simp only [timeGuards, List.mem_filterMap] at h
  obtain ⟨c, hc, hcA⟩ := h
  have hholds := henv _ hc
  split at hcA
  · rename_i j A' j' j'' i'
    split_ifs at hcA with hg
    obtain ⟨rfl, rfl, hij⟩ := hg
    cases hcA
    simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hholds
    have := hholds k
    simp only [TimeValuation.set, hij, ↓reduceIte] at this
    rcases this with h1 | h2
    · exact h1 hobs
    · exact h2 hk
  · rename_i j j'' i' A' j'
    split_ifs at hcA with hg
    obtain ⟨rfl, rfl, hij⟩ := hg
    cases hcA
    simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hholds
    have := hholds k
    simp only [TimeValuation.set, hij, ↓reduceIte] at this
    rcases this with h1 | h2
    · exact h1 hk
    · exact h2 hobs
  · simp at hcA

/-- **The time-guard leaf closer.**  An observed action meets a time-guarded universal
negative of the same action (modulo the theory, after substituting the definitions) at a
slot the context orders before the guard's bound. -/
def timeGuardClash (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  let guards := timeGuards ctx
  !guards.isEmpty && registry.theory.openSubst &&
    let obs := obsActions ctx
    (guards.any fun g => obs.any fun o => sameHead o.1 g.1) &&
      let defs := ctxDefs registry.theory ctx
      -- the cheap head test first, then the ordering, then the comparison modulo the theory
      guards.any fun g => obs.any fun o =>
        sameHead o.1 g.1 && before ctx o.2 g.2
          && actOpenEq registry.theory defs (defs.length + 1) o.1 g.1

/-- **Soundness.** -/
theorem timeGuardClash_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : timeGuardClash registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, henv⟩ := hreal
  simp only [timeGuardClash, Bool.and_eq_true, List.any_eq_true] at hchk
  obtain ⟨⟨_, hs⟩, _, g, hg, o, ho, ⟨-, hbefore⟩, hact⟩ := hchk
  have hdefs := ctxDefs_sound registry henv
  have hlt := before_sound registry henv hbefore
  have hobs : dt.actionAtIdx (o.1.evalT registry.theory tv) (iv o.2) := by
    simp only [obsActions, List.mem_filterMap] at ho
    obtain ⟨c, hc, hco⟩ := ho
    split at hco
    · cases hco
      exact henv _ hc
    · simp at hco
  rw [actOpenEq_sound registry.theory hs tv hdefs hact] at hobs
  exact timeGuards_sound registry henv hg (iv o.2) hlt hobs

/-- **The ordering leaf closer.**  A negated ordering atom `¬(#a < #b)` whose slots the
context orders, `#a` strictly before `#b`. -/
def orderClash (ctx : Ctx Sig) : Bool :=
  ctx.any fun c => match c with
    | .formula (.atom false (.tLt a b)) => before ctx a b
    | _ => false

/-- **Soundness.** -/
theorem orderClash_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (hchk : orderClash ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  obtain ⟨tv, iv, henv⟩ := hreal
  obtain ⟨c, hc, hcc⟩ := List.any_eq_true.mp hchk
  split at hcc
  · rename_i a b
    have hneg := henv _ hc
    simp only [Constraint.holds, NNFFormula.evalT, FormulaAtom.evalT] at hneg
    exact hneg (before_sound registry henv hcc)
  · simp at hcc

/-! ## Regression examples -/

namespace TimeGuardDemo

open OpenEqualityDemo (sig towerReg)

private def run (t : sig.GTermPattern) : GActionPattern sig := .ProtoAction .run [t]
private def key (a b : Nat) : sig.GTermPattern :=
  .func .exp [.func .exp [.concrete (.const "g"), .metaVar ⟨a⟩], .metaVar ⟨b⟩]

/-- `Run((g^x)^y)` at `#1` before `#0`, and the guarded negative
`∀#9. ¬Run((g^y)^x) @ #9 ∨ ¬(#9 < #0)`: the two keys agree modulo the tower theory. -/
def guardedCtx : Ctx sig :=
  [.observed (run (key 0 1)) ⟨1⟩, Constraint.ltIdx ⟨1⟩ ⟨0⟩,
   .formula (.allT ⟨9⟩ (.or (.atom false (.action (run (key 1 0)) ⟨9⟩))
     (.atom false (.tLt ⟨9⟩ ⟨0⟩))))]

example : timeGuardClash towerReg guardedCtx = true := by decide

/-- Without the ordering, the guard does not apply. -/
example : timeGuardClash towerReg (guardedCtx.erase (Constraint.ltIdx ⟨1⟩ ⟨0⟩)) = false := by
  decide

/-- `¬(#0 < #1)` against `#0 = #2` and `#2 < #1`: the negated ordering is refuted through the
slot equation. -/
def orderCtx : Ctx sig :=
  [.formula (.atom false (.tLt ⟨0⟩ ⟨1⟩)), .formula (.atom true (.tEq ⟨0⟩ ⟨2⟩)),
   Constraint.ltIdx ⟨2⟩ ⟨1⟩]

example : orderClash orderCtx = true := by decide

/-- Without the slot equation nothing orders `#0` before `#1`. -/
example : orderClash (orderCtx.erase (.formula (.atom true (.tEq ⟨0⟩ ⟨2⟩)))) = false := by
  decide

end TimeGuardDemo

end TamaleanCore.Refutation.Checker
