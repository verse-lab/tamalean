import Tamalean.Engine.Proof.Invariants.KeyedOrigin
import Tamalean.Core.Proof.Invariants.InvariantCoverSound
import Tamalean.Core.Proof.Invariants.KuLogSound
import Tamalean.Core.Theory.DestructorLayerSound

/-!
# Where a keyed term comes from: the proofs

That the classes the analysis computes mean what they say, that every carrier made of a certified
theory and destructor equations qualifies, and the certificates of the keyed origin sources.  The
code they are about is in `KeyedOrigin.lean`.
-/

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
  | concrete t =>
      cases t with
      | const c =>
          show Free V.sym _
          rw [GTermPattern.eval_concrete, hcar.const]
          exact free_const c
      | fresh n =>
          show Free V.sym _
          rw [GTermPattern.eval_concrete, hcar.fresh]
          exact free_fresh n
      | func _ _ => trivial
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
  | concrete t => intro a h e he; simp [sdec] at he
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
  | concrete t => intro h; simp [reach] at h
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
  | concrete t =>
      intro h hsub
      cases t with
      | const c =>
          rw [GTermPattern.eval_concrete, hcar.const] at hsub
          exact absurd hsub GTerm.IsSubterm.not_const
      | fresh n =>
          rw [GTermPattern.eval_concrete, hcar.fresh] at hsub
          exact absurd hsub GTerm.IsSubterm.not_fresh
      | func _ _ => simp [inner] at h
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
  | metaVar x => exact .inr (inner_sound hcar ρ sf _ h hsub)
  | concrete t => exact .inr (inner_sound hcar ρ sf _ h hsub)

/-! ## The invariant -/

/-- A protocol step before `p` sent exactly `S`. -/
def SentBefore (ps : List (GLawfulProtocolRule Sig)) (dt : GDetailedTrace Sig) (S : Sig.GTerm)
    (p : Nat) : Prop :=
  ∃ r, ∃ hr : r < dt.length, r < p ∧ (dt[r]'hr).lawfulRule ∈ ps ∧
    GFact.Out S ∈ (dt[r]'hr).conclusion

/-- `KU(t)` was logged before `p`. -/
def LoggedBefore (dt : GDetailedTrace Sig) (t : Sig.GTerm) (p : Nat) : Prop :=
  ∃ j, ∃ hj : j < dt.length, j < p ∧ GAction.KU t ∈ (dt[j]'hj).label

theorem LoggedBefore.mono {dt : GDetailedTrace Sig} {t : Sig.GTerm} {p p' : Nat} (hle : p ≤ p')
    (h : LoggedBefore dt t p) : LoggedBefore dt t p' := by
  obtain ⟨j, hj, hjp, h⟩ := h
  exact ⟨j, hj, Nat.lt_of_lt_of_le hjp hle, h⟩

/-- The invariant's conclusion at `p`: `sym(m, k)` was sent by a protocol step before `p`, or
its message and its key were both logged as `KU` before `p` (the attacker built it, as with
Tamarin's construction rule `[KU(m), KU(k)] → KU(sym(m, k))`).  Monotone in `p`. -/
def Goal (ps : List (GLawfulProtocolRule Sig)) (dt : GDetailedTrace Sig) (sym : Sig.FunSym)
    (m k : Sig.GTerm) (p : Nat) : Prop :=
  SentBefore ps dt (.func sym [m, k]) p ∨ (LoggedBefore dt m p ∧ LoggedBefore dt k p)

theorem Goal.mono {ps : List (GLawfulProtocolRule Sig)} {dt : GDetailedTrace Sig}
    {sym : Sig.FunSym} {m k : Sig.GTerm} :
    ∀ p p', p ≤ p' → Goal ps dt sym m k p → Goal ps dt sym m k p' := by
  rintro p p' hle (⟨r, hr, hrp, h⟩ | ⟨hm, hk⟩)
  · exact .inl ⟨r, hr, Nat.lt_of_lt_of_le hrp hle, h⟩
  · exact .inr ⟨hm.mono hle, hk.mono hle⟩

section Origin

variable {registry : GRuleRegistry Sig} {thys : List Sig.FunSym}
  {axioms : List (GLawfulRewriteRule Sig.toGTermSignature)} {ps : List (GLawfulProtocolRule Sig)}
  {P : PosTable Sig SF}

/-- **The invariant**: whatever the attacker knows that contains `sym(m, k)`, after `p` steps,
`sym(m, k)` was sent by a protocol step before `p`, or `KU(m)` and `KU(k)` were logged before
`p`. -/
theorem origin (hk : Checked V registry thys axioms ps P) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (m k : Sig.GTerm) :
    ∀ p T, (GTerm.func V.sym [m, k]).IsSubterm T → KnownAt registry dt p T →
      Goal ps dt V.sym m k p := by
  have hcar := hk.carrier
  -- the table's invariant, at every reachable state
  have hinv : ∀ (i : Nat) {s : GState Sig}, GSteps registry initialState (dt.take i) s →
      ∀ f ∈ s, FactInv (domain V) (γ V) P f :=
    invariant registry hk.table hk.std.1 hk.frFromFresh htr hfu (domain_sound hcar)
      (fun n _ => free_fresh n) (fun n _ => free_fresh n)
  refine knowledge_induction hk.std hk.split htr _ _ Goal.mono ?_ ?_ ?_ ?_ ?_ ?_ (by simp)
  · -- atoms: no application inside
    intro p q hq hqp T hsub hT _
    have heq := eq_of_isSubterm_atom hsub hT
    rw [← heq] at hT
    rcases hT with hT | hT <;> exact hT.elim
  · -- construction
    intro p below q hq hqp f as hnd hargs _ hsub
    rcases hk.funs f hnd with hw | ht
    · rw [hcar.argw f hw] at hsub
      rcases isSubterm_func_cases hsub with heq | ⟨c, hc, hsub'⟩
      · -- the constructed term: its message and key were consumed as `KU`, logged earlier
        injection heq with _ hargsEq
        have hlog : ∀ t ∈ [m, k], LoggedBefore dt t p := by
          intro t ht
          have htm : t ∈ as.map registry.theory.normTerm := by rw [← hargsEq]; exact ht
          obtain ⟨c, hc, hct⟩ := List.mem_map.mp htm
          have hKU := hargs c hc
          rw [hct] at hKU
          obtain ⟨j, hj, hjq, hlab⟩ := ku_logged hk.split hKU
          exact ⟨j, hj, Nat.lt_trans hjq hqp, hlab⟩
        exact .inr ⟨hlog m (by simp), hlog k (by simp)⟩
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        exact below q hqp _ hsub' (.inl (hargs c' hc'))
    · obtain ⟨c, hc, hsub'⟩ := hcar.alien f ht as _ hsub
      exact below q hqp _ hsub' (.inl (hargs c hc))
  · -- network receipt of a protocol output
    intro p below r hr hrp hmem hside hpremS T hOut hsub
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
        Goal ps dt V.sym m k p := by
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
    · exact .inl ⟨r, hr, hrp, hmem, by rw [heq]; exact hOut⟩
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

/-- A rule that concludes and logs one `KU pat` concludes whatever it logs. -/
theorem ku_conclusion_of_label {step : GStep Sig} {pat : Sig.GTermPattern}
    (hC : step.lawfulRule.rule.conclusions = [.KU pat])
    (hA : step.lawfulRule.rule.actions = [.KU pat]) {t : Sig.GTerm}
    (h : GAction.KU t ∈ step.label) : GFact.KU t ∈ step.conclusion := by
  rw [GStep.label, hA] at h
  rw [GStep.conclusion, hC]
  simp only [List.map_cons, List.map_nil, Multiset.mem_coe, List.mem_singleton,
    evalT_actKU, GAction.KU.injEq] at h
  simp [h]

/-- **The steps that log `KU`** are `coerce`, `pub`, `gen_fresh` and the construction rules:
protocol rules log protocol actions only, and the other attacker rules log no `KU`. -/
theorem ku_label_rule (hs : ProtocolSplit registry axioms ps thys) {step : GStep Sig}
    (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm} (h : GAction.KU t ∈ step.label) :
    step.lawfulRule = AttackerRules.coerce Sig ∨ step.lawfulRule = AttackerRules.pub Sig ∨
      step.lawfulRule = AttackerRules.genFresh Sig ∨
      ∃ f, Sig.isDestructor f = false ∧
        step.lawfulRule.rule = AttackerRules.kuApplyRule Sig f := by
  rcases rule_cases hs hmem with hb | ⟨f, hf, hku⟩ | ⟨ax, _, hkd⟩ | hps
  · rcases hb with h' | h' | h' | h' | h' | h' | h'
    · rw [GStep.label, h'] at h
      simp [AttackerRules.fr, GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at h
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
    · rw [GStep.label, h'] at h
      simp [AttackerRules.isend, GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at h
    · rw [GStep.label, h'] at h; simp [AttackerRules.irecv] at h
    · rw [GStep.label, h'] at h; simp [AttackerRules.iequality] at h
  · exact .inr (.inr (.inr ⟨f, hf, hku⟩))
  · rw [GStep.label, AttackerRules.kdRulesOf_actions Sig hkd] at h; simp at h
  · rcases hps with ⟨f, -, -, i, -, hkdt⟩ | ⟨u, hu, -⟩ | hps
    · obtain ⟨ap, hap, -⟩ := GStep.mem_label.mp h
      rw [hkdt] at hap; simp [AttackerRules.kdTheoryRule] at hap
    · simp at hu
    · obtain ⟨ap, hap, hev⟩ := GStep.mem_label.mp h
      obtain ⟨s, args, rfl⟩ := hs.action_shape hps hap
      simp [GActionPattern.evalT, GTheory.normAction_eq, GAction.mapTerms,
        GActionPattern.eval] at hev

/-- A step that logs `KU t` concludes `KU t`. -/
theorem ku_conclusion_of_ku_label (hs : ProtocolSplit registry axioms ps thys)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) {j : Nat} (hj : j < dt.length)
    {t : Sig.GTerm} (hlab : GAction.KU t ∈ (dt[j]'hj).label) :
    GFact.KU t ∈ (dt[j]'hj).conclusion := by
  rcases ku_label_rule hs (registry.rule_mem_of_traces htr hj) hlab with h | h | h | ⟨f, _, h⟩
  · exact ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl) (by rw [h]; rfl) hlab
  · exact ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl) (by rw [h]; rfl) hlab
  · exact ku_conclusion_of_label (pat := AttackerRules.x) (by rw [h]; rfl) (by rw [h]; rfl) hlab
  · exact ku_conclusion_of_label (by rw [h]; rfl) (by rw [h]; rfl) hlab

/-- A step that logs `KU` has exactly one conclusion. -/
theorem conclusion_unique_of_ku_label (hs : ProtocolSplit registry axioms ps thys)
    {step : GStep Sig} (hmem : step.lawfulRule ∈ registry.rules) {t : Sig.GTerm}
    (h : GAction.KU t ∈ step.label) {F G : GFact Sig} (hF : F ∈ step.conclusion)
    (hG : G ∈ step.conclusion) : F = G := by
  rcases ku_label_rule hs hmem h with h' | h' | h' | ⟨f, _, h'⟩
  · simp only [GStep.conclusion, h', AttackerRules.coerce, Multiset.mem_coe, List.map_cons,
      List.map_nil, List.mem_singleton] at hF hG
    rw [hF, hG]
  · simp only [GStep.conclusion, h', AttackerRules.pub, Multiset.mem_coe, List.map_cons,
      List.map_nil, List.mem_singleton] at hF hG
    rw [hF, hG]
  · simp only [GStep.conclusion, h', AttackerRules.genFresh, Multiset.mem_coe, List.map_cons,
      List.map_nil, List.mem_singleton] at hF hG
    rw [hF, hG]
  · simp only [GStep.conclusion, h', AttackerRules.kuApplyRule, Multiset.mem_coe,
      List.map_cons, List.map_nil, List.mem_singleton] at hF hG
    rw [hF, hG]

/-- Protocol steps conclude no attacker knowledge. -/
theorem proto_no_knowledge (hs : ProtocolSplit registry axioms ps thys)
    {dt : GDetailedTrace Sig} {r : Nat} (hr : r < dt.length)
    (hps : (dt[r]'hr).lawfulRule ∈ ps) {S : Sig.GTerm} :
    GFact.KU S ∉ (dt[r]'hr).conclusion ∧ GFact.KD S ∉ (dt[r]'hr).conclusion := by
  constructor <;> intro h <;> obtain ⟨fp, hfp, hev⟩ := GStep.mem_conclusion.mp h <;>
    rcases hs.conclusion_shape hps hfp with ⟨t, rfl⟩ | ⟨s, args, rfl⟩ <;>
    simp [GFactPattern.evalT, GTheory.normFact_eq, GFact.mapTerms, GFactPattern.eval] at hev

/-- A satisfied predicate on `Nat` has a least witness. -/
private theorem exists_min {Q : Nat → Prop} :
    ∀ q, Q q → ∃ q₀, q₀ ≤ q ∧ Q q₀ ∧ ∀ p < q₀, ¬ Q p := by
  intro q
  induction q using Nat.strongRecOn with
  | _ q ih =>
    intro hq
    by_cases h : ∃ p < q, Q p
    · obtain ⟨p, hp, hQp⟩ := h
      obtain ⟨q₀, hle, hQ, hmin⟩ := ih p hp hQp
      exact ⟨q₀, by omega, hQ, hmin⟩
    · exact ⟨q, Nat.le_refl _, hq, fun p hp hQp => h ⟨p, hp, hQp⟩⟩

/-- Known terms are normal forms. -/
theorem known_normal {dt : GDetailedTrace Sig} {q : Nat} {S : Sig.GTerm}
    (hK : KnownAt registry dt q S) : registry.theory.normTerm S = S := by
  rcases hK with ⟨s, hpre, h⟩ | ⟨s, hpre, h⟩
  · have hn := hpre.state_normalized (initialState_normalized registry.theory)
    have : registry.theory.normFact (GFact.KU S) = GFact.KU S := by
      rcases h with h | h
      · exact hn.1 _ h
      · exact hn.2 _ h
    simpa [GTheory.normFact_eq, GFact.mapTerms] using this
  · have hn := hpre.state_normalized (initialState_normalized registry.theory)
    have : registry.theory.normFact (GFact.KD S) = GFact.KD S := by
      rcases h with h | h
      · exact hn.1 _ h
      · exact hn.2 _ h
    simpa [GTheory.normFact_eq, GFact.mapTerms] using this

/-- **The source.**  If `sym(m, k)` is attacker knowledge after `q` steps, then before `q`
either an honest output `Out(sym(m, k))` was available, or `KU(m)` and `KU(k)` were. -/
theorem source (hk : Checked V registry thys axioms ps P) {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique) (m k : Sig.GTerm) {q : Nat}
    (hK : KnownAt registry dt q (.func V.sym [m, k])) :
    ReachableFactBefore registry dt q (GFact.Out (.func V.sym [m, k])) ∨
      (ReachableFactBefore registry dt q (GFact.KU m) ∧
        ReachableFactBefore registry dt q (GFact.KU k)) := by
  classical
  have hSn := known_normal hK
  rw [hk.carrier.argw _ hk.carrier.sym_argw] at hSn
  simp only [List.map_cons, List.map_nil, GTerm.func.injEq, List.cons.injEq, true_and,
    and_true] at hSn
  obtain ⟨hmn, hkn⟩ := hSn
  obtain ⟨q₀, hq₀q, hq₀, hmin⟩ := exists_min (Q := fun p => KnownAt registry dt p
    (.func V.sym [m, k])) q hK
  -- the step that created the first knowledge of `sym(m, k)`
  obtain ⟨j, hj, hjq₀, hC⟩ : ∃ j, ∃ hj : j < dt.length, j < q₀ ∧
      (GFact.KU (.func V.sym [m, k]) ∈ (dt[j]'hj).conclusion ∨
        GFact.KD (.func V.sym [m, k]) ∈ (dt[j]'hj).conclusion) := by
    rcases hq₀ with ⟨s, hpre, hKU⟩ | ⟨s, hpre, hKD⟩
    · obtain ⟨j, hj, hjq, hc, -, -⟩ := fact_origin hpre hKU
      exact ⟨j, hj, hjq, .inl hc⟩
    · obtain ⟨j, hj, hjq, hc, -, -⟩ := fact_origin hpre hKD
      exact ⟨j, hj, hjq, .inr hc⟩
  have hj1 : j + 1 = q₀ := by
    by_contra hne
    apply hmin (j + 1) (by omega)
    rcases hC with h | h
    · exact .inl (avail_after htr hj h)
    · exact .inr (avail_after htr hj h)
  rcases origin hk htr hfu m k q₀ _ (.refl _) hq₀ with
    ⟨r, hr, hrq₀, hps, hOut⟩ | ⟨hlm, hlk⟩
  · have hrj : r ≠ j := by
      intro hrj
      subst hrj
      rcases hC with h | h
      · exact (proto_no_knowledge hk.split hr hps).1 h
      · exact (proto_no_knowledge hk.split hr hps).2 h
    left
    obtain ⟨s, hs, hmem⟩ := avail_after htr hr hOut
    refine ⟨r + 1, by omega, s, hs, ?_⟩
    rw [GTheory.normFact_eq]
    simpa [GFact.mapTerms, hk.carrier.argw _ hk.carrier.sym_argw, hmn, hkn] using hmem
  · -- an argument logged before `q₀` was logged before the step `j` that first concluded
    -- `sym(m, k)`: a step logging `KU` concludes only that, and an argument is smaller
    have hreach : ∀ t, sizeOf t < sizeOf (GTerm.func V.sym [m, k]) →
        registry.theory.normTerm t = t → LoggedBefore dt t q₀ →
        ReachableFactBefore registry dt q (GFact.KU t) := by
      intro t hsz htn ⟨j', hj', hj'q₀, hlab⟩
      have hKUt := ku_conclusion_of_ku_label hk.split htr hj' hlab
      by_cases hj'j : j' = j
      · subst hj'j
        exfalso
        have hmem := registry.rule_mem_of_traces htr hj'
        rcases hC with h | h
        · have := conclusion_unique_of_ku_label hk.split hmem hlab h hKUt
          simp only [GFact.KU.injEq] at this
          rw [this] at hsz
          exact Nat.lt_irrefl _ hsz
        · have := conclusion_unique_of_ku_label hk.split hmem hlab h hKUt
          simp at this
      · obtain ⟨s, hs, hmem⟩ := avail_after htr hj' hKUt
        refine ⟨j' + 1, by omega, s, hs, ?_⟩
        rw [GTheory.normFact_eq]
        simpa [GFact.mapTerms, htn] using hmem
    right
    exact ⟨hreach m (by simp; omega) hmn hlm, hreach k (by simp; omega) hkn hlk⟩

/-! ## Packaged as source refinements -/

/-- The shared soundness core: a realized context in which `sym(m, k)` is known at
`querySlot`. -/
theorem cases_realize (hk : Checked V registry thys axioms ps P) (m k : Sig.GTermPattern)
    {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) (hfu : dt.FreshUnique)
    {ctx : Ctx Sig} {querySlot : TimeMetaId} (tv : Sig.TermValuation) (iv : TimeValuation)
    (hπ : Providers dt π)
    (henv : ∀ c ∈ ctx, c.holds registry dt tv iv π) {next : Supply} (hnext : next.Bounds ctx)
    (hq : querySlot.val < ctxSlotCeil ctx)
    (hK : KnownAt registry dt (iv querySlot)
      (.func V.sym [registry.theory.normTerm (m.eval tv), registry.theory.normTerm (k.eval tv)])) :
    ∃ sourceCase ∈ cases V.sym m k,
      CtxRealized registry dt (sourceCase.materialize querySlot next.slot ctx) := by
  rcases source hk htr hfu _ _ hK with h | h
  · refine ⟨_, List.mem_cons_self .., ?_⟩
    refine FactSourceCase.realized_of_reachable_sameValuation _ tv iv hπ henv hnext hq ?_ rfl
    intro F hF
    simp only [List.mem_singleton] at hF
    subst F
    rw [evalT_Out, GTermPattern.eval_func, hk.carrier.argw _ hk.carrier.sym_argw]
    simpa using h
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_singleton_self _), ?_⟩
    refine FactSourceCase.realized_of_reachable_sameValuation _ tv iv hπ henv hnext hq ?_ rfl
    intro F hF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl
    · rw [evalT_KU]; exact h.1
    · rw [evalT_KU]; exact h.2

/-- The certificate of `refinedKU`. -/
theorem refinedKU_sound (hk : Checked V registry thys axioms ps P) (m k : Sig.GTermPattern) :
    (refinedKU hk m k).Sound := by
  intro dt htr hfu next ctx cs hnext hcs querySlot hknow hreal
  simp only [Option.some.injEq] at hcs
  subst cs
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  obtain ⟨state, hpre, hF⟩ := henv _ hknow
  have hq : querySlot.val < ctxSlotCeil ctx :=
    slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas])
  rw [evalT_KU, GTermPattern.eval_func, hk.carrier.argw _ hk.carrier.sym_argw] at hF
  exact cases_realize hk m k htr hfu tv iv hπ henv hnext hq
    (.inl ⟨state, hpre, by simpa using hF⟩)

/-- The certificate of `refinedKD`. -/
theorem refinedKD_sound (hk : Checked V registry thys axioms ps P) (m k : Sig.GTermPattern) :
    (refinedKD hk m k).Sound := by
  intro dt htr hfu next ctx cs hnext hcs querySlot hknow hreal
  simp only [Option.some.injEq] at hcs
  subst cs
  obtain ⟨tv, iv, π, hπ, henv⟩ := hreal
  obtain ⟨state, hpre, hF⟩ := henv _ hknow
  have hq : querySlot.val < ctxSlotCeil ctx :=
    slot_lt_ctxSlotCeil hknow (by simp [Constraint.timeMetas])
  rw [evalT_KD, GTermPattern.eval_func, hk.carrier.argw _ hk.carrier.sym_argw] at hF
  exact cases_realize hk m k htr hfu tv iv hπ henv hnext hq
    (.inr ⟨state, hpre, by simpa using hF⟩)

/-- The certificate of `originKU`. -/
theorem originKU_sound (hk : Checked V registry thys axioms ps P) : (originKU hk).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined (refinedKU_sound hk _ _)

/-- The certificate of `originKD`. -/
theorem originKD_sound (hk : Checked V registry thys axioms ps P) : (originKD hk).Sound :=
  fun _ => (registry.rawSources_sound _).withRefined (refinedKD_sound hk _ _)

/-- **The keyed-origin sources are sound.** -/
theorem sources_sound (hk : Checked V registry thys axioms ps P) :
    ∀ r ∈ sources hk, r.Sound := by
  simp only [sources, List.mem_cons, List.not_mem_nil, or_false]
  rintro r (rfl | rfl)
  · exact originKU_sound hk
  · exact originKD_sound hk

end Origin

end Tamalean.Core.KeyedOrigin
