module

public import Tamalean.Engine.Proof.Invariants.KeyedOrigin
public import Tamalean.Core.Proof.Invariants.InvariantCoverSound
import Tamalean.Core.Normalized.Origination
import Tamalean.Core.Proof.Constraints.ConstraintSound
import Tamalean.Core.Proof.Constraints.ExpandSound
import Tamalean.Core.Proof.Constraints.Extending
public import Tamalean.Core.Proof.Invariants.KnowledgeInvariantSound
public import Tamalean.Core.Theory.DestructorLayerSound
import Tamalean.Core.Normalized.FreshnessSound
import Tamalean.Core.Normalized.StandardRegistrySound

/-!
# Where a keyed term comes from: the proofs

That the classes the analysis computes mean what they say, that every carrier made of a certified
theory and destructor equations qualifies, and where a keyed term comes from (`source_steps`),
which the graph source's certificate reads (`KeyedOriginGraphSound.lean`).  The code they are
about is in `KeyedOrigin.lean`.
-/

public section

namespace Tamalean.Core.KeyedOrigin

open Tamalean.Core Tamalean.Core.KnowledgeInvariant Tamalean.Core.InvariantCover

open Tamalean.Core.Refutation.Checker

variable {Sig : GProtocolSignature}
variable {π : Nat → Nat → Option (Nat × Nat)}

/-! ## The view and the carrier -/

/-- `t` contains no application of `sym`. -/
def Free (sym : Sig.FunSym) (t : Sig.GTerm) : Prop := ∀ bs, ¬ (GTerm.func sym bs).IsSubterm t

theorem free_fresh {sym : Sig.FunSym} (n : Nat) : Free sym (.fresh n) :=
  fun _ h => GTerm.IsSubterm.not_fresh h

theorem free_const {sym : Sig.FunSym} (c : String) : Free sym (.const c) :=
  fun _ h => GTerm.IsSubterm.not_const h

/-- **Every carrier made of a certified theory `R` and destructor equations is one**, for a
keyed symbol at which it is argument-wise: argument-wise at its own opaque heads, and at `R`'s
symbols by the alien law (`withDestructors_alien_subterm`). -/
theorem Carrier.ofWithDestructors (R : RTheory Sig.toGTermSignature)
    (D : DestructorRules Sig.toGTermSignature) (hc : R.Composable) (hd : D.DisjointFrom R)
    (sym : Sig.FunSym) (hsym : (RTheory.withDestructors R D hc hd).isOpaque sym = true) :
    Carrier (GTheory.ofRTheory (RTheory.withDestructors R D hc hd))
      ⟨sym, (RTheory.withDestructors R D hc hd).isOpaque, fun f => !R.isOpaque f⟩ where
  argw := fun f hf as => (RTheory.withDestructors R D hc hd).gated.argwise f hf as
  alien := by
    intro f hf as bs h
    have hR : R.isOpaque sym = true := by
      have : destrOpaque R D sym = true := hsym
      simp only [destrOpaque, Bool.and_eq_true] at this
      exact this.1
    exact withDestructors_alien_subterm R D hc hd (by simpa using hf) as h
      (fun g cs hu => by cases hu; exact hR)
  sym_argw := hsym
  fresh := fun _ => rfl
  const := fun _ => rfl

variable {T : GTheory Sig} {V : View Sig}

/-- An application of a head other than `sym`, argument-wise or of the builtin, to arguments
whose normal forms are free, has a free normal form. -/
theorem free_func (hcar : Carrier T V) {f : Sig.FunSym} (hf : f ≠ V.sym)
    (hw : V.argw f = true ∨ V.thy f = true) (as : List Sig.GTerm)
    (h : ∀ a ∈ as, Free V.sym (T.normTerm a)) : Free V.sym (T.normTerm (.func f as)) := by
  intro bs hsub
  rcases hw with hw | ht
  · rw [hcar.argw f hw] at hsub
    rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub'⟩
    · injection heq with h1; exact hf h1.symm
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
      exact h a ha bs hsub'
  · obtain ⟨a, ha, hsub'⟩ := hcar.alien f ht as bs hsub
    exact h a ha bs hsub'

/-! ## The classes of the position table -/

theorem allFree_bot {vs : List SF} (h : allFree vs = .bot) : SF.bot ∈ vs := by
  unfold allFree at h
  split_ifs at h with h1
  · simpa using h1

theorem allFree_free {vs : List SF} (h : allFree vs = .free) : ∀ v ∈ vs, v = .free := by
  unfold allFree at h
  split_ifs at h with h1 h2
  · intro v hv; simpa using List.all_eq_true.mp h2 v hv

variable (V)

theorem svL_eq (env : TermMetaId → SF) :
    ∀ ps : List Sig.GTermPattern, svL V env ps = ps.map (sv V env)
  | [] => by simp [svL]
  | p :: ps => by simp [svL, svL_eq env ps]

/-- The meaning of a class. -/
def γ : SF → Sig.GTerm → Prop
  | .bot, _ => False
  | .free, t => Free V.sym t
  | .top, _ => True

variable {V}

theorem sv_sound (hcar : Carrier T V) (env : TermMetaId → SF) (ρ : Sig.TermValuation)
    (henv : ∀ m, γ V (env m) (T.normTerm (ρ m))) :
    ∀ p : Sig.GTermPattern, γ V (sv V env p) (T.normTerm (p.eval ρ)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => exact henv m
  | const c =>
      show Free V.sym _
      rw [GTermPattern.eval_const, hcar.const]
      exact free_const c
  | fresh n =>
      show Free V.sym _
      rw [GTermPattern.eval_fresh, hcar.fresh]
      exact free_fresh n
  | func f ps ih =>
      simp only [sv, svL_eq]
      split_ifs with hf hw
      · trivial
      · cases hc : allFree (ps.map (sv V env)) with
        | bot =>
            exfalso
            obtain ⟨p, hp, hpb⟩ := List.mem_map.mp (allFree_bot hc)
            have := ih p hp
            rw [hpb] at this
            exact this
        | free =>
            show Free V.sym _
            rw [GTermPattern.eval_func]
            refine free_func hcar hf (by simpa using hw) _ ?_
            intro a ha
            obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
            have := ih p hp
            rw [allFree_free hc _ (List.mem_map_of_mem hp)] at this
            exact this
        | top => trivial
      · trivial

theorem sdec_sound (hcar : Carrier T V) (ρ : Sig.TermValuation) :
    ∀ (p : Sig.GTermPattern) (a : SF), γ V a (T.normTerm (p.eval ρ)) →
      ∀ e ∈ sdec V a p, γ V e.2 (T.normTerm (ρ e.1)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m =>
      intro a h e he
      simp only [sdec, List.mem_singleton] at he
      subst he; simpa using h
  | fresh _ | const _ => intro a h e he; simp [sdec] at he
  | func f ps ih =>
      intro a h e he
      simp only [sdec] at he
      split_ifs at he with hc
      · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨rfl, hw⟩ := hc
        have hfree : Free V.sym (T.normTerm ((GTermPattern.func f ps).eval ρ)) := h
        rw [GTermPattern.eval_func, hcar.argw f hw] at hfree
        have hargs : ∀ q ∈ ps, Free V.sym (T.normTerm (q.eval ρ)) := by
          intro q hq bs hsub
          exact hfree bs (hsub.trans (GTerm.IsSubterm.of_mem
            (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩)))
        have key : ∀ qs : List Sig.GTermPattern, (∀ q ∈ qs, q ∈ ps) →
            ∀ e ∈ sdecL V qs, γ V e.2 (T.normTerm (ρ e.1)) := by
          intro qs
          induction qs with
          | nil => intro _ e he; simp [sdecL] at he
          | cons q qs ihq =>
              intro hsub e he
              simp only [sdecL, List.mem_append] at he
              rcases he with he | he
              · exact ih q (hsub q (by simp)) .free (hargs q (hsub q (by simp))) e he
              · exact ihq (fun r hr => hsub r (by simp [hr])) e he
        exact key ps (fun q hq => hq) e he
      · simp at he

/-- **The classes' meaning is sound.** -/
theorem domain_sound (hcar : Carrier T V) : Sound (domain V) T (γ V) where
  top := fun _ => trivial
  bot := fun _ h => h
  le := by
    intro a b t hab ha
    cases a <;> cases b <;> simp [domain, SF.le] at hab <;> first | exact ha | trivial
  meet := by
    intro a b t ha hb
    cases a <;> cases b <;> first | exact ha | exact hb
  pubC := by
    intro t ht
    cases t with
    | const c => exact free_const c
    | fresh _ => exact ht.elim
    | func _ _ => exact ht.elim
  eval := fun env ρ p henv => sv_sound hcar env ρ henv p
  dec := fun p a ρ h e he => sdec_sound hcar ρ p a h e he

/-! ## The check on the rules -/

variable (V)

variable {V}

theorem reachL_iff (x : TermMetaId) :
    ∀ ps : List Sig.GTermPattern, reachL V x ps = true ↔ ∃ q ∈ ps, reach V x q = true
  | [] => by simp [reachL]
  | p :: ps => by simp [reachL, reachL_iff x ps]

theorem innerL_iff (sf : TermMetaId → Bool) :
    ∀ ps : List Sig.GTermPattern, innerL V sf ps = true ↔ ∀ q ∈ ps, inner V sf q = true
  | [] => by simp [innerL]
  | p :: ps => by simp [innerL, innerL_iff sf ps]

/-- A reached metavariable's value sits in the pattern's normal form. -/
theorem reach_sub (hcar : Carrier T V) (ρ : Sig.TermValuation) (x : TermMetaId) :
    ∀ p : Sig.GTermPattern, reach V x p = true →
      (T.normTerm (ρ x)).IsSubterm (T.normTerm (p.eval ρ)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar y =>
      intro h
      simp only [reach, decide_eq_true_eq] at h
      subst h
      exact .refl _
  | fresh _ | const _ => intro h; simp [reach] at h
  | func f ps ih =>
      intro h
      simp only [reach, Bool.and_eq_true] at h
      obtain ⟨hw, hL⟩ := h
      obtain ⟨q, hq, hqx⟩ := (reachL_iff x ps).mp hL
      rw [GTermPattern.eval_func, hcar.argw f hw]
      exact (ih q hq hqx).trans (GTerm.IsSubterm.of_mem
        (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨q, hq, rfl⟩, rfl⟩))

/-- **`inner` is sound**: `sym(…)` inside the normal form sits inside a safe metavariable's
value. -/
theorem inner_sound (hcar : Carrier T V) (ρ : Sig.TermValuation) (sf : TermMetaId → Bool)
    {bs : List Sig.GTerm} :
    ∀ p : Sig.GTermPattern, inner V sf p = true →
      (GTerm.func V.sym bs).IsSubterm (T.normTerm (p.eval ρ)) →
        ∃ x, sf x = true ∧ (GTerm.func V.sym bs).IsSubterm (T.normTerm (ρ x)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar x => intro h hsub; exact ⟨x, h, hsub⟩
  | const c =>
      intro h hsub
      rw [GTermPattern.eval_const, hcar.const] at hsub
      exact absurd hsub GTerm.IsSubterm.not_const
  | fresh n =>
      intro h hsub
      rw [GTermPattern.eval_fresh, hcar.fresh] at hsub
      exact absurd hsub GTerm.IsSubterm.not_fresh
  | func f ps ih =>
      intro h hsub
      simp only [inner, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        Bool.or_eq_true] at h
      obtain ⟨⟨hf, hw⟩, hL⟩ := h
      have hall := (innerL_iff sf ps).mp hL
      rw [GTermPattern.eval_func] at hsub
      rcases hw with hw | ht
      · rw [hcar.argw f hw] at hsub
        rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub'⟩
        · injection heq with h1; exact absurd h1.symm hf
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
          exact ih q hq (hall q hq) hsub'
      · obtain ⟨a, ha, hsub'⟩ := hcar.alien f ht _ bs hsub
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
        exact ih q hq (hall q hq) hsub'

/-- **`outOK` is sound**: `sym(…)` inside an output is the output itself, or sits inside a safe
metavariable's value. -/
theorem outOK_sound (hcar : Carrier T V) (ρ : Sig.TermValuation) (sf : TermMetaId → Bool)
    {bs : List Sig.GTerm} (p : Sig.GTermPattern) (h : outOK V sf p = true)
    (hsub : (GTerm.func V.sym bs).IsSubterm (T.normTerm (p.eval ρ))) :
    GTerm.func V.sym bs = T.normTerm (p.eval ρ) ∨
      ∃ x, sf x = true ∧ (GTerm.func V.sym bs).IsSubterm (T.normTerm (ρ x)) := by
  cases p with
  | func f ps =>
      simp only [outOK] at h
      split_ifs at h with hf
      · subst hf
        rw [GTermPattern.eval_func, hcar.argw _ hcar.sym_argw] at hsub ⊢
        rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub'⟩
        · exact .inl heq
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ha
          exact .inr (inner_sound hcar ρ sf q ((innerL_iff sf ps).mp h q hq) hsub')
      · exact .inr (inner_sound hcar ρ sf _ h hsub)
  | metaVar x | fresh _ | const _ => exact .inr (inner_sound hcar ρ sf _ h hsub)

/-! ## The invariant -/

/-- The attacker received `S` before `p`: an output `Out(S)` is in a state reached before `p`,
and a step of `irecv` before `p`, the receipt of the output, concluded `KD(S)`. -/
def ReceivedBefore (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig) (S : Sig.GTerm)
    (p : Nat) : Prop :=
  (∃ i, i < p ∧ ∃ s, GSteps registry initialState (dt.take i) s ∧ GFact.Out S ∈ s) ∧
    ∃ q, ∃ hq : q < dt.length, q < p ∧ (dt[q]'hq).lawfulRule = AttackerRules.irecv Sig ∧
      GFact.KD S ∈ (dt[q]'hq).conclusion

/-- The attacker built `sym(m, k)` before `p`: a step before `p` fired the construction rule of
`sym` (`AttackerRules.kuApplyLawful`, Tamarin's `[KU(m), KU(k)] → KU(sym(m, k))`), the normal
forms of its parameters are `m` and `k`, and `KU(m)` and `KU(k)` were in the state before it. -/
def ConstructedBefore (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig)
    (sym : Sig.FunSym) (m k : Sig.GTerm) (p : Nat) : Prop :=
  ∃ b, ∃ hb : b < dt.length, b < p ∧ (dt[b]'hb).theory = registry.theory ∧
    (dt[b]'hb).sideConditionsHold ∧ (dt[b]'hb).lawfulRule = AttackerRules.kuApplyLawful Sig sym ∧
    (List.range (Sig.funArity sym)).map
      (fun i => registry.theory.normTerm ((dt[b]'hb).valuation ⟨i⟩)) = [m, k] ∧
    KUAt registry dt b m ∧ KUAt registry dt b k

/-- The invariant's conclusion at `p`: the attacker received `sym(m, k)` from an output before
`p`, or built it from its message and its key before `p`.  Monotone in `p`. -/
def Goal (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig) (sym : Sig.FunSym)
    (m k : Sig.GTerm) (p : Nat) : Prop :=
  ReceivedBefore registry dt (.func sym [m, k]) p ∨ ConstructedBefore registry dt sym m k p

theorem Goal.mono {registry : GRuleRegistry Sig} {dt : GDetailedTrace Sig}
    {sym : Sig.FunSym} {m k : Sig.GTerm} :
    ∀ p p', p ≤ p' → Goal registry dt sym m k p → Goal registry dt sym m k p' := by
  rintro p p' hle (⟨⟨i, hip, h⟩, q, hq, hqp, hc⟩ | ⟨b, hb, hbp, h⟩)
  · exact .inl ⟨⟨i, Nat.lt_of_lt_of_le hip hle, h⟩, q, hq, Nat.lt_of_lt_of_le hqp hle, hc⟩
  · exact .inr ⟨b, hb, Nat.lt_of_lt_of_le hbp hle, h⟩

section Origin

variable {registry : GRuleRegistry Sig} {thys : List Sig.FunSym}
  {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
  {P : PosTable Sig SF}

/-- **The invariant**: whatever the attacker knows that contains `sym(m, k)`, after `p` steps,
the attacker received `sym(m, k)` from an output before `p`, or built it from `m` and `k` before
`p` (`Goal`).  The first knowledge of a term that contains `sym(m, k)` is the receipt of an
honest output of `sym(m, k)` itself or the construction of `sym(m, k)`: every other step's
conclusion contains `sym(m, k)` only inside a term the attacker knew before. -/
theorem origin (hk : Checked V registry thys axioms ps P) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (m k : Sig.GTerm) :
    ∀ p T, (GTerm.func V.sym [m, k]).IsSubterm T → KnownAt registry dt p T →
      Goal registry dt V.sym m k p := by
  have hcar := hk.carrier
  -- the table's invariant, at every reachable state
  have hinv : ∀ (i : Nat) {s : GState Sig}, GSteps registry initialState (dt.take i) s →
      ∀ f ∈ s, FactInv (domain V) (γ V) P f :=
    invariant registry hk.table hk.std.1 hk.frFromFresh htr hfu (domain_sound hcar)
      (fun n _ => free_fresh n) (fun n _ => free_fresh n)
  refine knowledge_induction_steps hk.std hk.split htr _ _ Goal.mono ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
  · -- atoms: no application inside
    intro p q hq hqp T hsub hT _
    have heq := eq_of_isSubterm_atom hsub hT
    rw [← heq] at hT
    rcases hT with hT | hT <;> exact hT.elim
  · -- construction
    intro p below q hq hqp f as hnd hargs _ hsub hrule has
    rcases hk.funs f hnd with hw | ht
    · rw [hcar.argw f hw] at hsub
      rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub'⟩
      · -- the constructed term: the step of `sym`'s construction rule, which consumed the
        -- message and the key as `KU`
        injection heq with hf hargsEq
        subst hf
        have hku : ∀ t ∈ [m, k], KUAt registry dt q t := by
          intro t ht
          have htm : t ∈ as.map registry.theory.normTerm := by rw [← hargsEq]; exact ht
          obtain ⟨c, hc, hct⟩ := List.mem_map.mp htm
          rw [← hct]
          exact hargs c hc
        have hside : (dt[q]'hq).sideConditionsHold := by
          obtain ⟨_, hsteps⟩ := htr
          obtain ⟨_, _, _, htrans⟩ := hsteps.decompose hq
          exact htrans.side
        refine .inr ⟨q, hq, hqp, registry.step_theory htr hq, hside,
          StandardRegistry.kuApply_lawful hk.std (registry.rule_mem_of_traces htr hq) hrule, ?_,
          hku m (by simp), hku k (by simp)⟩
        rw [hargsEq, has, List.map_map]
        rfl
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        exact below q hqp _ hsub' (.inl (hargs c' hc'))
    · obtain ⟨c, hc, hsub'⟩ := hcar.alien f ht as _ hsub
      exact below q hqp _ hsub' (.inl (hargs c hc))
  · -- network receipt of a protocol output
    intro p below r hr hrp hmem hside hpremS T hOut hsub hrecv
    obtain ⟨s, hpre, hprem⟩ := hpremS
    have hth : (dt[r]'hr).theory = registry.theory := registry.step_theory htr hr
    have hpremInv : ∀ g ∈ (dt[r]'hr).premise, FactInv (domain V) (γ V) P g :=
      fun g hg => hinv r hpre g (hprem g hg)
    have hfr : ∀ x, GFactPattern.Fr (.metaVar x) ∈ (dt[r]'hr).lawfulRule.rule.premises →
        γ V (if ([] : List String).contains (dt[r]'hr).lawfulRule.rule.name then
          (domain V).frIn else (domain V).frOut)
          (registry.theory.normTerm ((dt[r]'hr).valuation x)) := by
      intro x hx
      have hFr : GFact.Fr (registry.theory.normTerm ((dt[r]'hr).valuation x)) ∈
          (dt[r]'hr).premise := by
        have := GStep.mem_premise.mpr ⟨_, hx, rfl⟩
        rwa [hth, evalT_Fr, GTermPattern.eval_metaVar] at this
      have hfresh := reachable_Fr_isFresh registry hk.std.1 hpre (hprem _ hFr)
      have hF : Free V.sym (registry.theory.normTerm ((dt[r]'hr).valuation x)) := by
        revert hfresh
        cases registry.theory.normTerm ((dt[r]'hr).valuation x) with
        | fresh n => intro _; exact free_fresh n
        | const _ => intro h; exact h.elim
        | func _ _ => intro h; exact h.elim
      split <;> exact hF
    have henv := envOf_sound (names := []) (domain_sound hcar) (dt[r]'hr) hth hside hpremInv hfr
    -- a safe metavariable: received before the step, or free
    have hsafe : ∀ x, safe V P (dt[r]'hr).lawfulRule x = true →
        (GTerm.func V.sym [m, k]).IsSubterm
          (registry.theory.normTerm ((dt[r]'hr).valuation x)) →
        Goal registry dt V.sym m k p := by
      intro x hx hsx
      simp only [safe, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at hx
      rcases hx with ⟨G, hG, hGx⟩ | hfree
      · obtain ⟨q, rfl⟩ : ∃ q, G = .In q := by
          cases G <;> first | exact ⟨_, rfl⟩ | simp at hGx
        have hIn : GFact.In (registry.theory.normTerm (q.eval (dt[r]'hr).valuation)) ∈ s := by
          apply hprem
          have := GStep.mem_premise.mpr ⟨_, hG, rfl⟩
          rwa [hth, evalT_In] at this
        obtain ⟨j, hjr, hKU⟩ := in_ku hk.split htr hpre hIn
        exact below j (Nat.lt_trans hjr hrp) _ (hsx.trans (reach_sub hcar _ x q hGx))
          (.inl hKU)
      · have := henv x
        rw [hfree] at this
        exact absurd hsx (this [m, k])
    obtain ⟨F, hF, hFe⟩ := GStep.mem_conclusion.mp hOut
    obtain ⟨tp, rfl⟩ : ∃ tp, F = .Out tp := by
      cases F with
      | Out tp => exact ⟨tp, rfl⟩
      | _ => simp [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms,
          GFactPattern.eval] at hFe
    rw [hth, evalT_Out] at hFe
    injection hFe with hT
    subst hT
    have hok : outOK V (safe V P (dt[r]'hr).lawfulRule) tp = true := by
      have := List.all_eq_true.mp hk.outs _ hmem
      simp only [ruleOK, List.all_eq_true] at this
      simpa using this _ hF
    rcases outOK_sound hcar _ _ tp hok hsub with heq | ⟨x, hx, hsx⟩
    · -- the honest output of `sym(m, k)` itself, received at `q'`
      obtain ⟨q', hq', hrq', hq'p, hirecv, hKD⟩ := hrecv
      obtain ⟨s, hs, hmemOut⟩ := avail_after htr hr hOut
      exact .inl ⟨⟨r + 1, by omega, s, hs, by rw [heq]; exact hmemOut⟩,
        ⟨q', hq', hq'p, hirecv, by rw [heq]; exact hKD⟩⟩
    · exact hsafe x hx hsx
  · -- deconstruction: the result sits in the carrier
    intro p below q hq hqp ax hax _ hcarK _ hsub
    have hok := List.all_eq_true.mp hk.axioms_ok ax hax
    unfold axiomOK at hok
    split at hok
    · rename_i x hx
      rw [Bool.and_eq_true] at hok
      obtain ⟨c, hc, hcx⟩ := List.any_eq_true.mp hok.1
      simp only [Bool.and_eq_true] at hcx
      rw [hx, GTermPattern.eval_metaVar] at hsub
      exact below q hqp _ (hsub.trans (reach_sub hcar _ x c hcx.2)) (.inr (hcarK c hc hcx.1))
    · simp at hok
  · -- theory deconstruction: as construction at a theory head
    intro p below q _ hqp f hf _ as _ _ _ _ hknown hsub
    have hok := List.all_eq_true.mp hk.thys_ok f hf
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
      at hok
    rcases hok with ht | ⟨hw, hne⟩
    · obtain ⟨c, hc, hsub'⟩ := hcar.alien f ht as _ hsub
      exact below q hqp _ hsub' (hknown c hc)
    · rw [hcar.argw f hw] at hsub
      rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub'⟩
      · injection heq with h1; exact absurd h1.symm hne
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        exact below q hqp _ hsub' (hknown c' hc')
  · -- deconstruction below the root: the result sits in the rule's carrier
    intro p below q _ hqp ax hax d hd _ hcarK _ hsub
    have hok := List.all_eq_true.mp hk.axioms_ok ax hax
    unfold axiomOK at hok
    split at hok
    · rename_i x hx
      rw [Bool.and_eq_true, List.all_eq_true] at hok
      rw [hx, GTermPattern.eval_metaVar] at hsub
      exact below q hqp _ (hsub.trans (reach_sub hcar _ x d.carrier (hok.2 d hd))) (.inr hcarK)
    · simp at hok

/-! ## From the invariant to a source -/

/-- **The source, by its steps**: if `sym(m, k)` is attacker knowledge after `q` steps, then a
step `j` sent it, with `j + 1 < q`: an output `Out p` of the step's rule has the normal form
`sym(m, k)`, and the output was in a state that a step before `q` reached; or a step of `sym`'s
construction rule built it at `m` and `k` before `q`.  What the graph source names as nodes
(`KeyedOriginGraphSound.lean`). -/
theorem source_steps (hk : Checked V registry thys axioms ps P) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (m k : Sig.GTerm) {q : Nat}
    (hK : KnownAt registry dt q (.func V.sym [m, k])) :
    (∃ j, ∃ hj : j < dt.length, j + 1 < q ∧ (dt[j]'hj).lawfulRule ∈ registry.rules ∧
      (dt[j]'hj).theory = registry.theory ∧ (dt[j]'hj).sideConditionsHold ∧
      ∃ p, GFactPattern.Out p ∈ (dt[j]'hj).lawfulRule.rule.conclusions ∧
        registry.theory.normTerm (p.eval (dt[j]'hj).valuation) = .func V.sym [m, k]) ∨
    (∃ b, ∃ hb : b < dt.length, b < q ∧ (dt[b]'hb).theory = registry.theory ∧
      (dt[b]'hb).sideConditionsHold ∧
      (dt[b]'hb).lawfulRule = AttackerRules.kuApplyLawful Sig V.sym ∧
      (List.range (Sig.funArity V.sym)).map
        (fun i => registry.theory.normTerm ((dt[b]'hb).valuation ⟨i⟩)) = [m, k]) := by
  rcases origin hk htr hfu m k q _ (.refl _) hK with
    ⟨⟨i, hiq, s, hpre, hout⟩, -⟩ | ⟨b, hb, hbq, hth, hside, hrule, hargs, -, -⟩
  · -- the output's sender: the step that concluded it
    obtain ⟨j, hj, hji, hconc, hrule, hside⟩ := fact_origin hpre hout
    have hT := registry.step_theory htr hj
    obtain ⟨F, hF, hFe⟩ := GStep.mem_conclusion.mp hconc
    rw [hT] at hFe
    cases F with
    | Out p =>
        rw [evalT_Out, GFact.Out.injEq] at hFe
        exact .inl ⟨j, hj, by omega, hrule, hT, hside, p, hF, hFe⟩
    | KU _ | KD _ | In _ | Fr _ | ProtoFact _ _ => simp at hFe
  · exact .inr ⟨b, hb, hbq, hth, hside, hrule, hargs⟩

/-! ## The keyed term's instance -/

section Cases

variable (hk : Checked V registry thys axioms ps P) (m k : Sig.GTermPattern) (tv : Sig.TermValuation)

include hk in
/-- The keyed term's instance, normalized: `sym` of the normal forms of its message and key. -/
theorem eval_keyed :
    registry.theory.normTerm ((GTermPattern.func V.sym [m, k]).eval tv) =
      .func V.sym [registry.theory.normTerm (m.eval tv), registry.theory.normTerm (k.eval tv)] := by
  rw [GTermPattern.eval_func, hk.carrier.argw _ hk.carrier.sym_argw]
  simp

end Cases

end Origin

end Tamalean.Core.KeyedOrigin
