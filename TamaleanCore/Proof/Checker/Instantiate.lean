import TamaleanCore.Normalized.FormulaInst
import TamaleanCore.Proof.Constraints.Constraint
import TamaleanCore.Proof.Matching.MatchSound
import TamaleanCore.Proof.Constraints.OpenEquality
import TamaleanCore.Proof.Constraints.TimeGuard
import TamaleanCore.Proof.Constraints.ClashCloser

/-!
# One reuse step: instantiating a universal of the context

A formula of the context whose leading block of universals (message and time binders, in any
order) is `∀x̄ ∀#ī. d₁ ∨ … ∨ dₙ` holds at every value of its binders.  `instantiateE` takes the
values from the plan (`σb`, `ρb`), drops each disjunct the context refutes (`refutedIn`:
Tamarin's atom valuation, comparing atoms syntactically, after substituting the context's
definitions, or modulo the theory), and returns the rest, instantiated.  A lemma
`∀x̄ ∀#ī. G₁@#i₁ ∧ … ∧ Gₖ@#iₖ ⇒ ψ` is applicable when the binders are chosen so that every
guard `¬Gⱼ@#iⱼ` is refuted by an observation, and every equality of the antecedent (Tamarin's
equality guard, the disjunct `¬(s = t)`) by the context: the residual is then `ψ` alone.  The
checker never matches: whatever bindings the plan supplies are sound, since a universal holds at
any values and a dropped disjunct is false.

A seeded lemma's binders are first moved above every variable of the context (`mapVars` by a
shift, `ReusableLemma.seeded`), so substituting the context's terms under the lemma's inner binders
captures nothing; the substitution is capture-checked anyway.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-! ## The shift above a context -/

/-- Move every term variable up by `off`. -/
def shiftM (off : Nat) : TermMetaId → TermMetaId := fun m => ⟨m.val + off⟩

/-- Move every time variable up by `off`. -/
def shiftT (off : Nat) : TimeMetaId → TimeMetaId := fun i => ⟨i.val + off⟩

theorem shiftM_injective (off : Nat) : Function.Injective (shiftM off) := by
  intro a b h
  cases a; cases b
  simp only [shiftM, TermMetaId.mk.injEq] at h
  congr 1
  omega

theorem shiftT_injective (off : Nat) : Function.Injective (shiftT off) := by
  intro a b h
  cases a; cases b
  simp only [shiftT, TimeMetaId.mk.injEq] at h
  congr 1
  omega

/-- A closed formula means the same after a shift. -/
theorem NNFFormula.evalT_shift_closed (T : GTheory Sig) (dt : GDetailedTrace Sig)
    {φ : NNFFormula Sig} (hc : φ.closed = true) (offM offT : Nat)
    (tv : Sig.TermValuation) (iv : TimeValuation) :
    (φ.mapVars (shiftM offM) (shiftT offT)).evalT T dt tv iv ↔ φ.evalT T dt tv iv := by
  rw [NNFFormula.evalT_mapVars T dt (shiftM_injective offM) (shiftT_injective offT)]
  simp only [NNFFormula.closed, Bool.and_eq_true, List.isEmpty_iff] at hc
  exact NNFFormula.evalT_congr_free T dt φ (by simp [hc.1]) (by simp [hc.2])

/-! ## The instantiation step -/

namespace Refutation.Checker

/-- Substitute the context's definitions into every argument of an action. -/
def resolveAct (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) :
    GActionPattern Sig → GActionPattern Sig
  | .Fresh a => .Fresh (resolveN defs n a)
  | .K a => .K (resolveN defs n a)
  | .KU a => .KU (resolveN defs n a)
  | .ProtoAction x as => .ProtoAction x (as.map (resolveN defs n))

theorem resolveAct_evalT (T : GTheory Sig) (tv : Sig.TermValuation)
    {defs : List (TermMetaId × Sig.GTermPattern)}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) (n : Nat)
    (A : GActionPattern Sig) : (resolveAct defs n A).evalT T tv = A.evalT T tv := by
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A <;>
    simp [resolveAct, GActionPattern.eval, GAction.mapTerms, List.map_map, Function.comp_def,
      resolveN_sound T tv hdefs]

/-- Two atoms denote the same proposition: syntactically; or syntactically after substituting
the context's definitions; or, under the open-comparison gate, as the same slots and terms
modulo the definitions and the theory. -/
def atomEquiv (T : GTheory Sig) (defs : List (TermMetaId × Sig.GTermPattern)) (n : Nat) :
    FormulaAtom Sig → FormulaAtom Sig → Bool
  | .tEq i j, .tEq k l => decide (i = k ∧ j = l) || decide (i = l ∧ j = k)
  | .tLt i j, .tLt k l => decide (i = k ∧ j = l)
  | .action A i, .action B j =>
      decide (i = j) &&
        (decide (A = B) || decide (resolveAct defs n A = resolveAct defs n B) ||
          (T.openSubst && sameHead A B && actOpenEq T defs n A B))
  | .mEq p q, .mEq p' q' =>
      decide (p = p' ∧ q = q') || decide (p = q' ∧ q = p') ||
        decide (resolveN defs n p = resolveN defs n p' ∧ resolveN defs n q = resolveN defs n q') ||
        decide (resolveN defs n p = resolveN defs n q' ∧ resolveN defs n q = resolveN defs n p') ||
        (T.openSubst && openEq T (resolveN defs n p) (resolveN defs n p')
          && openEq T (resolveN defs n q) (resolveN defs n q')) ||
        (T.openSubst && openEq T (resolveN defs n p) (resolveN defs n q')
          && openEq T (resolveN defs n q) (resolveN defs n p'))
  | _, _ => false

theorem atomEquiv_sound (T : GTheory Sig) (dt : GDetailedTrace Sig) (tv : Sig.TermValuation)
    (iv : TimeValuation) {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat}
    (hdefs : ∀ d ∈ defs, T.normTerm (tv d.1) = T.normTerm (d.2.eval tv)) :
    ∀ {a b : FormulaAtom Sig}, atomEquiv T defs n a b = true →
      (a.evalT T dt tv iv ↔ b.evalT T dt tv iv) := by
  intro a b h
  cases a <;> cases b <;> simp only [atomEquiv, Bool.false_eq_true] at h
  case tEq.tEq i j k l =>
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [FormulaAtom.evalT]
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Iff.rfl
    · exact ⟨Eq.symm, Eq.symm⟩
  case tLt.tLt i j k l =>
    simp only [decide_eq_true_eq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact Iff.rfl
  case action.action A i B j =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨rfl, (h | h) | ⟨⟨hs, _⟩, hact⟩⟩ := h
    · subst h; exact Iff.rfl
    · simp only [FormulaAtom.evalT]
      rw [← resolveAct_evalT T tv hdefs n A, ← resolveAct_evalT T tv hdefs n B, h]
    · simp only [FormulaAtom.evalT]
      rw [actOpenEq_sound T hs tv hdefs hact]
  case mEq.mEq p q p' q' =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [FormulaAtom.evalT, GTheory.TermEq]
    rcases h with (((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hp, hq⟩) | ⟨hp, hq⟩) | ⟨⟨hs, hp⟩, hq⟩) |
        ⟨⟨hs, hp⟩, hq⟩)
    · exact Iff.rfl
    · exact ⟨Eq.symm, Eq.symm⟩
    · have hp' := congrArg (fun r => T.normTerm (r.eval tv)) hp
      have hq' := congrArg (fun r => T.normTerm (r.eval tv)) hq
      simp only [resolveN_sound T tv hdefs] at hp' hq'
      rw [hp', hq']
    · have hp' := congrArg (fun r => T.normTerm (r.eval tv)) hp
      have hq' := congrArg (fun r => T.normTerm (r.eval tv)) hq
      simp only [resolveN_sound T tv hdefs] at hp' hq'
      rw [hp', hq']
      exact ⟨Eq.symm, Eq.symm⟩
    · have hp' := openEq_sound T hs hp tv
      have hq' := openEq_sound T hs hq tv
      rw [resolveN_sound T tv hdefs, resolveN_sound T tv hdefs] at hp' hq'
      rw [hp', hq']
    · have hp' := openEq_sound T hs hp tv
      have hq' := openEq_sound T hs hq tv
      rw [resolveN_sound T tv hdefs, resolveN_sound T tv hdefs] at hp' hq'
      rw [hp', hq']
      exact ⟨Eq.symm, Eq.symm⟩

/-- The checker's closers that decide an equation false modulo the theory: a clash of heads
or sorts, a contradiction after substituting the definitions, distinct fresh names. -/
def theoryClash (registry : GRuleRegistry Sig) (ctx : Ctx Sig) : Bool :=
  clashEquation registry ctx || openContra registry ctx || sortedClash registry ctx
    || atomDistinctClash registry ctx

theorem theoryClash_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    (ctx : Ctx Sig) (h : theoryClash registry ctx = true)
    (hreal : CtxRealized registry dt ctx) : False := by
  simp only [theoryClash, Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact clashEquation_sound registry ctx h hreal
  · exact openContra_sound registry ctx h hreal
  · exact sortedClash_sound registry ctx h hreal
  · exact atomDistinctClash_sound registry ctx h hreal

/-- A disjunct the context makes false (Tamarin's atom valuation): `ff`; a negated equation
between equal terms, or an equation the checker's closers refute modulo the theory
(`theoryClash`); `¬(#i = #i)`; an ordering atom the context's `before` relation decides; or an
atom whose complement the context holds. -/
def refutedIn (registry : GRuleRegistry Sig) (defs : List (TermMetaId × Sig.GTermPattern))
    (n : Nat) (ctx : Ctx Sig) : NNFFormula Sig → Bool
  | .ff => true
  | .atom b a =>
      (match b, a with
        | false, .mEq p q =>
            decide (p = q) || decide (resolveN defs n p = resolveN defs n q) ||
              (registry.theory.openSubst &&
                openEq registry.theory (resolveN defs n p) (resolveN defs n q))
        | false, .tLt i j => before ctx i j
        | true, .tLt i j => decide (i = j) || before ctx j i
        | true, .tEq i j => before ctx i j || before ctx j i
        | false, .tEq i j => decide (i = j)
        | true, .mEq p q => theoryClash registry (.formula (.atom true (.mEq p q)) :: ctx)
        | _, _ => false)
      || ctx.any fun c => match c with
        | .formula (.atom b' a') => (b' != b) && atomEquiv registry.theory defs n a a'
        | _ => false
  | _ => false

theorem refutedIn_sound (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (tv : Sig.TermValuation) (iv : TimeValuation) {defs : List (TermMetaId × Sig.GTermPattern)}
    {n : Nat} {ctx : Ctx Sig}
    (hdefs : ∀ d ∈ defs,
      registry.theory.normTerm (tv d.1) = registry.theory.normTerm (d.2.eval tv))
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∀ {d : NNFFormula Sig}, refutedIn registry defs n ctx d = true →
      ¬ d.evalT registry.theory dt tv iv := by
  intro d h
  cases d with
  | ff => simp [NNFFormula.evalT]
  | atom b a =>
      simp only [refutedIn, Bool.or_eq_true, List.any_eq_true] at h
      rcases h with h | ⟨c, hc, hca⟩
      · cases b <;> cases a <;> simp only [Bool.false_eq_true] at h
        · rename_i i j
          have := before_sound registry henv h
          simp only [NNFFormula.evalT, FormulaAtom.evalT, Classical.not_not]
          exact this
        · rename_i i j
          simp only [decide_eq_true_eq] at h
          subst h
          simp [NNFFormula.evalT, FormulaAtom.evalT]
        · rename_i p q
          simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at h
          simp only [NNFFormula.evalT, FormulaAtom.evalT, GTheory.TermEq, Classical.not_not]
          rcases h with (rfl | hpq) | ⟨hs, hpq⟩
          · rfl
          · have := congrArg (fun r => registry.theory.normTerm (r.eval tv)) hpq
            simpa only [resolveN_sound registry.theory tv hdefs] using this
          · have := openEq_sound registry.theory hs hpq tv
            rwa [resolveN_sound registry.theory tv hdefs,
              resolveN_sound registry.theory tv hdefs] at this
        · rename_i i j
          simp only [Bool.or_eq_true, decide_eq_true_eq] at h
          simp only [NNFFormula.evalT, FormulaAtom.evalT]
          rcases h with rfl | h
          · exact Nat.lt_irrefl _
          · have := before_sound registry henv h; omega
        · rename_i i j
          simp only [Bool.or_eq_true] at h
          simp only [NNFFormula.evalT, FormulaAtom.evalT]
          rcases h with h | h
          · have := before_sound registry henv h; omega
          · have := before_sound registry henv h; omega
        · rename_i p q
          intro hpq
          refine theoryClash_sound registry (dt := dt) _ h ⟨tv, iv, ?_⟩
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hpq
          · exact henv c hc
      · cases c with
        | formula ψ =>
            cases ψ with
            | atom b' a' =>
                simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hca
                obtain ⟨hb, he⟩ := hca
                have hiff := atomEquiv_sound registry.theory dt tv iv hdefs (a := a) (b := a') he
                have hc' := henv _ hc
                simp only [Constraint.holds] at hc'
                cases b <;> cases b' <;> simp_all [NNFFormula.evalT]
            | _ => simp at hca
        | _ => simp at hca
  | _ => simp [refutedIn] at h

/-- The substitution of plan-supplied bindings, restricted to the peeled binders. -/
def instSubst (xs : List TermMetaId) (σb : Bindings Sig) : TermMetaId → Sig.GTermPattern :=
  fun y => if y ∈ xs then σb.toSubst y else .metaVar y

/-- The slot a time binder is bound to (itself when unbound). -/
def lookupSlot (ρb : List (TimeMetaId × TimeMetaId)) (i : TimeMetaId) : TimeMetaId :=
  match ρb.find? (fun p => p.1 == i) with
  | some p => p.2
  | none => i

def instSlots (is : List TimeMetaId) (ρb : List (TimeMetaId × TimeMetaId)) :
    TimeMetaId → TimeMetaId :=
  fun j => if j ∈ is then lookupSlot ρb j else j

/-- A timepoint equation with the smaller slot first, the form `Constraint.eqIdx` writes and
the syntactic closer compares against. -/
def canonTEq : NNFFormula Sig → NNFFormula Sig
  | .atom b (.tEq i j) => if j.val < i.val then .atom b (.tEq j i) else .atom b (.tEq i j)
  | φ => φ

theorem canonTEq_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) (tv : Sig.TermValuation)
    (iv : TimeValuation) (φ : NNFFormula Sig) :
    (canonTEq φ).evalT T dt tv iv ↔ φ.evalT T dt tv iv := by
  cases φ with
  | atom b a =>
      cases a with
      | tEq i j =>
          simp only [canonTEq]
          split
          · cases b <;> simp [NNFFormula.evalT, FormulaAtom.evalT, eq_comm]
          · exact Iff.rfl
      | _ => exact Iff.rfl
  | _ => exact Iff.rfl

/-- `canonTEq` at every atom, so a time equality opened later from a residual existential is
canonical too. -/
def canonTEqAll : NNFFormula Sig → NNFFormula Sig
  | .atom b a => canonTEq (.atom b a)
  | .and a b => .and (canonTEqAll a) (canonTEqAll b)
  | .or a b => .or (canonTEqAll a) (canonTEqAll b)
  | .allM s x b => .allM s x (canonTEqAll b)
  | .exM s x b => .exM s x (canonTEqAll b)
  | .allT i b => .allT i (canonTEqAll b)
  | .exT i b => .exT i (canonTEqAll b)
  | φ => φ

theorem canonTEqAll_evalT (T : GTheory Sig) (dt : GDetailedTrace Sig) :
    ∀ (φ : NNFFormula Sig) (tv : Sig.TermValuation) (iv : TimeValuation),
      (canonTEqAll φ).evalT T dt tv iv ↔ φ.evalT T dt tv iv
  | .tt, _, _ => Iff.rfl
  | .ff, _, _ => Iff.rfl
  | .atom b a, tv, iv => canonTEq_evalT T dt tv iv (.atom b a)
  | .and a b, tv, iv =>
      and_congr (canonTEqAll_evalT T dt a tv iv) (canonTEqAll_evalT T dt b tv iv)
  | .or a b, tv, iv =>
      or_congr (canonTEqAll_evalT T dt a tv iv) (canonTEqAll_evalT T dt b tv iv)
  | .allM s x b, tv, iv => by
      simp only [canonTEqAll, NNFFormula.evalT]
      exact forall_congr' fun t => imp_congr_right fun _ => canonTEqAll_evalT T dt b _ iv
  | .exM s x b, tv, iv => by
      simp only [canonTEqAll, NNFFormula.evalT]
      exact exists_congr fun t => and_congr_right fun _ => canonTEqAll_evalT T dt b _ iv
  | .allT i b, tv, iv => by
      simp only [canonTEqAll, NNFFormula.evalT]
      exact forall_congr' fun k => canonTEqAll_evalT T dt b tv _
  | .exT i b, tv, iv => by
      simp only [canonTEqAll, NNFFormula.evalT]
      exact exists_congr fun k => canonTEqAll_evalT T dt b tv _

/-- **The residual** of instantiating the context formula `φ` at `σb`/`ρb`: the body's
disjuncts the context does not refute, instantiated. -/
def instantiateE (registry : GRuleRegistry Sig) (defs : List (TermMetaId × Sig.GTermPattern))
    (n : Nat) (ctx : Ctx Sig) (φ : NNFFormula Sig) (σb : Bindings Sig)
    (ρb : List (TimeMetaId × TimeMetaId)) : Option (NNFFormula Sig) :=
  let p := φ.peelAll
  let σ := instSubst p.1 σb
  let ρ := instSlots p.2.1 ρb
  let kept := p.2.2.disjuncts.filter fun d => !refutedIn registry defs n ctx (d.subst σ ρ)
  if kept.all (·.captureFree σ ρ) then some (orList (kept.map (canonTEqAll ∘ (·.subst σ ρ))))
  else none

/-- **Soundness of an instantiation**: where the context and `φ` hold, so does the residual,
under the same valuations. -/
theorem instantiateE_sound (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    {defs : List (TermMetaId × Sig.GTermPattern)} {n : Nat} {ctx : Ctx Sig}
    {φ ψ : NNFFormula Sig} {σb : Bindings Sig} {ρb : List (TimeMetaId × TimeMetaId)}
    (h : instantiateE registry defs n ctx φ σb ρb = some ψ)
    (tv : Sig.TermValuation) (iv : TimeValuation)
    (hdefs : ∀ d ∈ defs,
      registry.theory.normTerm (tv d.1) = registry.theory.normTerm (d.2.eval tv))
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv)
    (hφ : φ.evalT registry.theory dt tv iv) : ψ.evalT registry.theory dt tv iv := by
  set T := registry.theory
  simp only [instantiateE] at h
  split_ifs at h with hcap
  simp only [Option.some.injEq] at h
  subst h
  set xs := φ.peelAll.1
  set is := φ.peelAll.2.1
  set body := φ.peelAll.2.2
  set σ := instSubst xs σb
  set ρ := instSlots is ρb
  -- the body holds at the instantiated valuations
  have hN := (NNFFormula.evalT_normalizeTv T dt φ tv iv).mp hφ
  have hb := NNFFormula.peelAllAux_inst T dt (fun y => (σ y).eval tv) (fun j => iv (ρ j))
    (fun id => T.normTerm (tv id)) iv φ [] []
    (by
      have e1 : overM ([] : List TermMetaId) (fun x => T.normTerm ((σ x).eval tv))
          (fun id => T.normTerm (tv id)) = fun id => T.normTerm (tv id) := by
        funext y; simp [overM]
      have e2 : overT ([] : List TimeMetaId) (fun j => iv (ρ j)) iv = iv := by
        funext j; simp [overT]
      rw [e1, e2]; exact hN)
  have eM : overM (φ.peelAllAux [] []).1 (fun x => T.normTerm ((σ x).eval tv))
      (fun id => T.normTerm (tv id)) = fun y => T.normTerm ((σ y).eval tv) := by
    funext y
    simp only [overM]
    split
    · rfl
    · rename_i hy
      have : σ y = .metaVar y := by
        simp only [σ, instSubst]
        rw [ite_eq_right (by simpa [xs, NNFFormula.peelAll] using hy)]
      rw [this]; rfl
  have eT : overT (φ.peelAllAux [] []).2.1 (fun j => iv (ρ j)) iv = fun j => iv (ρ j) := by
    funext j
    simp only [overT]
    split
    · rfl
    · rename_i hj
      have : ρ j = j := by
        simp only [ρ, instSlots]
        rw [ite_eq_right (by simpa [is, NNFFormula.peelAll] using hj)]
      rw [this]
  rw [eM, eT] at hb
  obtain ⟨d, hd, hdv⟩ := NNFFormula.exists_disjunct T dt _ _ body hb
  -- a refuted disjunct is false, so `d` was kept
  have hkept : refutedIn registry defs n ctx (d.subst σ ρ) = false := by
    cases hr : refutedIn registry defs n ctx (d.subst σ ρ)
    · rfl
    · exfalso
      apply refutedIn_sound registry dt tv iv hdefs henv hr
      have hdc : d.captureFree σ ρ = true := by
        cases d <;> simp_all [refutedIn, NNFFormula.subst, NNFFormula.captureFree]
      exact (NNFFormula.evalT_subst T dt d σ ρ tv iv hdc).mpr hdv
  have hmem : d ∈ body.disjuncts.filter fun d => !refutedIn registry defs n ctx (d.subst σ ρ) :=
    List.mem_filter.mpr ⟨hd, by simp [hkept]⟩
  apply orList_evalT
  refine ⟨canonTEqAll (d.subst σ ρ), List.mem_map.mpr ⟨d, hmem, rfl⟩, ?_⟩
  have hdc := List.all_eq_true.mp hcap d hmem
  exact (canonTEqAll_evalT T dt _ tv iv).mpr ((NNFFormula.evalT_subst T dt d σ ρ tv iv hdc).mpr hdv)

/-! ## Opening a time existential -/

/-- Open the context's `∃#i. ψ` at the fresh slot `#p`: add `ψ` with `#i` renamed to `#p`
(capture-checked).  Tamarin opens every existential of the constraint system at once (its
`S_∃`); the residual of a lemma often has one around a conjunction with a universal. -/
def openExistsGeneral (ctx : Ctx Sig) (bound : TimeMetaId) (body : NNFFormula Sig) :
    Option (List (Ctx Sig)) :=
  let p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
  let ρ : TimeMetaId → TimeMetaId := fun j => if j = bound then p else j
  if body.captureFree (fun y => .metaVar y) ρ then
    some [.formula (body.subst (fun y => .metaVar y) ρ) :: ctx]
  else none

theorem openExistsGeneral_sound (registry : GRuleRegistry Sig) {dt : GDetailedTrace Sig}
    {ctx : Ctx Sig} {bound : TimeMetaId} {body : NNFFormula Sig} {ctxs : List (Ctx Sig)}
    (hm : Constraint.formula (.exT bound body) ∈ ctx)
    (h : openExistsGeneral ctx bound body = some ctxs) (tv : Sig.TermValuation)
    (iv : TimeValuation) (henv : ∀ c ∈ ctx, c.holds registry dt tv iv) :
    ∃ ctx' ∈ ctxs, CtxRealized registry dt ctx' := by
  set T := registry.theory
  simp only [openExistsGeneral] at h
  split_ifs at h with hcap
  simp only [Option.some.injEq] at h
  subst h
  obtain ⟨k, hk⟩ : ∃ k, body.evalT T dt tv (iv.set bound k) := henv _ hm
  set p : TimeMetaId := ⟨ctxSlotCeil ctx⟩
  set ρ : TimeMetaId → TimeMetaId := fun j => if j = bound then p else j
  have hfresh : ∀ c ∈ ctx, ∀ u ∈ c.timeMetas, u ≠ p := by
    intro c hc u hu hup
    have := slot_lt_ctxSlotCeil hc hu
    rw [hup] at this
    exact Nat.lt_irrefl _ this
  refine ⟨_, List.mem_singleton_self _, tv, iv.set p k, ?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · show (body.subst (fun y => .metaVar y) ρ).evalT T dt tv (iv.set p k)
    rw [NNFFormula.evalT_subst T dt body _ ρ tv (iv.set p k) hcap]
    rw [NNFFormula.evalT_normalizeTv] at hk
    refine (NNFFormula.evalT_congr_free T dt body (fun _ _ => rfl) ?_).mpr hk
    intro j hj
    by_cases hjb : j = bound
    · subst hjb
      simp [ρ, TimeValuation.set]
    · have hfree : j ∈ (NNFFormula.exT bound body).freeTimeMetas := by
        simp [NNFFormula.freeTimeMetas, hj, hjb]
      have hjp := hfresh _ hm j (NNFFormula.mem_timeMetas_of_free _ hfree)
      simp [ρ, TimeValuation.set, hjb, hjp]
  · refine (Constraint.holds_congr_iv registry dt tv c ?_).mp (henv c hc)
    intro u hu
    simp [TimeValuation.set, hfresh c hc u hu]

end Refutation.Checker

end TamaleanCore
