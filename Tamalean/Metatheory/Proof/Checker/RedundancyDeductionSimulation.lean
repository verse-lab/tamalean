module

public import Tamalean.Metatheory.Proof.Checker.RedundancyDeduction

/-!
# Normal deduction at a theory's symbols: the elimination

Every valid trace has a counterpart that meets the criterion of normal deduction
(`normalDeduction`, `RedundancyDeduction.lean`), with the same labels apart from `KU` actions.
The proof is the papers' (CSF'12, extended version, Lemma 1, pp. 31–32; CSF'18, research report,
Theorem 1): an induction over the steps of the trace, which builds the new trace alongside and
keeps, between the states of the two runs,

    everything known stays known, as `KU` or as `KD`

(`Answers`: with it the linear facts and the persistent facts that are no knowledge).  The
states of the new run cannot offer every fact of the original's: a step such as
`d_exp_0(~h, ~y)` on a received `~h` concludes `KD(~h^~y)`, which no trace that meets the
criterion concludes; its counterpart has `KU(~h^~y)`.

* **The elimination** (`NormalDeduction.eliminate`; as a function of the theory symbols and
  the closure's block alone, `eliminateWith`): a fold over the trace that keeps the new trace
  built so far.  Each step is answered by a block (`answer`), appended without the steps that
  would derive known knowledge again (`appendNew`):
  - a step whose conclusions are known knowledge and that logs only `KU` (`skippable`: a
    `coerce`, any derivation of what is known): nothing;
  - a construction or a deconstruction at a theory symbol, at any argument, admitted or not:
    the theory's closure (`TheoryClosure`), whose arguments are known in the new run;
  - a destruction (`[KD c, KU k₁, …] --> [KD ρ]`) whose carrier the new run has as `KD`: the
    same step, after a `coerce` of each key it has only as `KD`.  Where the new run has the
    carrier only as `KU`: at a union symbol of the requirements, the block that gives `KU` of
    the part the step concludes (`unionAnswer`, from `ku_only_union`); otherwise the carrier
    was built from its arguments by its head's construction rule
    (`ku_only_argwise`), and the walk down the carrier (`rebaseOnto`, on the registry's closed
    walks, `walkOk`) answers: nothing where the conclusion's term is such an argument, as for
    every builtin's equation; the deconstruction rule one or more levels down the equation,
    whose `KD` premise the new run has, for a right-hand side that sits deeper
    (`dec(enc(g(x), k), k) = x`);
  - every other step (a protocol step, `fr`, `isend`, `irecv`, `pub`, `gen_fresh`, a
    construction outside the theory): the same step, after a `coerce` of each `KU` premise the
    new run has only as `KD`.
* **The theorems** (`eliminate_valid`, `eliminate_criterion`, `kuFreeLabels_eliminate`), from
  the simulation (`eliminate_simulates`), for every registry with the requirements
  (`NormalDeduction.Requirements`); the criterion implies normal construction's
  (`Requirements.normalConstruction_of_normalDeduction`).  None takes an earlier criterion as a
  hypothesis.
-/

public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff destruction?_spec readsKD readsKD_of_mem kuArg?_eq_some coverRule? coverRule?_spec covers_spec walkFuel not_kd_of_readsKD_false)
open Tamalean.Engine.DeconstructionFirst (destruction? kuArg?)

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## The relation between the two runs -/

/-- **The state `t` of the new run answers the state `s` of the original one**: it has at least
the linear facts, every persistent fact that is no knowledge, and everything known in `s` is
known in `t`, as `KU` or as `KD`. -/
def Answers (s t : GState Sig) : Prop :=
  s.linear ≤ t.linear ∧
    (∀ f ∈ s.persistent, f.isKU = false → f.isKD = false → f ∈ t.persistent) ∧
    ∀ u, Known s u → Known t u

namespace Answers

theorem refl (s : GState Sig) : Answers s s :=
  ⟨le_rfl, fun _ h _ _ => h, fun _ h => h⟩

/-- A state that offers more answers what the smaller one answers. -/
theorem mono {s t t' : GState Sig} (h : Answers s t) (hle : t.Le t') : Answers s t' :=
  ⟨le_trans h.1 hle.1, fun f hf h₁ h₂ => hle.2 (h.2.1 f hf h₁ h₂),
    fun u hu => (h.2.2 u hu).mono hle.2⟩

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **A step that concludes only knowledge is answered by any run after which its conclusions
are known.** -/
theorem of_known_conclusions {s s' t t' : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') (ha : Answers s t) (hle : t.Le t')
    (hc : ∀ f ∈ st.conclusion, ∃ u, (f = GFact.KU u ∨ f = GFact.KD u) ∧ Known t' u) :
    Answers s' t' := by
  have ha' := ha.mono hle
  cases hst with
  | mk _ frame _ _ _ _ =>
    have hlin : filterLinear st.conclusion = 0 :=
      Multiset.filter_eq_nil.mpr fun f hf => by
        obtain ⟨u, hu | hu, -⟩ := hc f hf <;> simp [hu]
    refine ⟨?_, fun f hf h₁ h₂ => ?_, fun u hu => ?_⟩
    · simp only [hlin, Multiset.add_zero]
      exact le_trans (Multiset.le_add_right _ _) ha'.1
    · rcases Finset.mem_union.mp hf with hf | hf
      · exact ha'.2.1 f hf h₁ h₂
      · simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
        obtain ⟨u, hu | hu, -⟩ := hc f hf.1
        · rw [hu] at h₁; cases h₁
        · rw [hu] at h₂; cases h₂
    · have key : ∀ f : GFact Sig, (f = .KU u ∨ f = .KD u) →
          f ∈ frame.persistent ∪ filterPersistent st.conclusion → Known t' u := by
        intro f hfu hf
        rcases Finset.mem_union.mp hf with hf | hf
        · refine ha'.2.2 u ?_
          rcases hfu with rfl | rfl
          · exact .inl hf
          · exact .inr hf
        · simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
          obtain ⟨u', hu', hk⟩ := hc f hf.1
          rcases hfu with rfl | rfl <;> rcases hu' with hu' | hu' <;> cases hu' <;> exact hk
      rcases hu with hu | hu
      · exact key _ (.inl rfl) hu
      · exact key _ (.inr rfl) hu

/-- **The same step answers a step** in a state that has its persistent premises. -/
theorem same_step {s s' t : GState Sig} {st : GStep Sig}
    (hst : GTransition registry s st s') (ha : Answers s t)
    (hpers : ∀ f ∈ st.premise, f.isPersistent = true → f ∈ t.persistent) :
    ∃ t', GTransition registry t st t' ∧ Answers s' t' := by
  cases hst with
  | mk _ frame hmem htheory hside _ =>
    obtain ⟨hl, hp, hk⟩ := ha
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 hl
    refine ⟨⟨frame.linear + u + filterLinear st.conclusion,
      t.persistent ∪ filterPersistent st.conclusion⟩, ?_, ?_, fun f hf h₁ h₂ => ?_,
      fun v hv => ?_⟩
    · refine GTransition.mk' st ⟨frame.linear + u, t.persistent⟩ hmem htheory hside ?_ ?_ rfl
      · intro f hf
        simp only [filterPersistent, Multiset.mem_toFinset, Multiset.mem_filter] at hf
        exact hpers f hf.1 hf.2
      · cases t
        simp only at hu ⊢
        rw [hu, Multiset.add_assoc, Multiset.add_comm (filterLinear _) u, ← Multiset.add_assoc]
    · refine Multiset.le_iff_exists_add.2 ⟨u, ?_⟩
      simp only
      rw [Multiset.add_assoc, Multiset.add_comm u, ← Multiset.add_assoc]
    · rcases Finset.mem_union.mp hf with hf | hf
      · exact Finset.mem_union_left _ (hp f hf h₁ h₂)
      · exact Finset.mem_union_right _ hf
    · have key : ∀ f : GFact Sig, (f = .KU v ∨ f = .KD v) →
          f ∈ frame.persistent ∪ filterPersistent st.conclusion →
          Known (⟨frame.linear + u + filterLinear st.conclusion,
            t.persistent ∪ filterPersistent st.conclusion⟩ : GState Sig) v := by
        intro f hfv hf
        rcases Finset.mem_union.mp hf with hf | hf
        · refine (hk v ?_).mono Finset.subset_union_left
          rcases hfv with rfl | rfl
          · exact .inl hf
          · exact .inr hf
        · rcases hfv with rfl | rfl
          · exact .inl (Finset.mem_union_right _ hf)
          · exact .inr (Finset.mem_union_right _ hf)
      rcases hv with hv | hv
      · exact key _ (.inl rfl) hv
      · exact key _ (.inr rfl) hv

end Answers

/-! ## The block that answers a step -/

section Answer

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]

/-- **The step may be left out**: it logs only `KU`, and concludes only knowledge of terms that
are known after `acc`. -/
@[expose] def skippable (acc : GDetailedTrace Sig) (st : GStep Sig) : Bool :=
  st.lawfulRule.rule.actions.all (·.isKU) &&
    st.lawfulRule.rule.conclusions.all fun C =>
      match C with
      | .KU p | .KD p => knownIn acc (registry.theory.normTerm (p.eval st.valuation))
      | _ => false

/-- **The `coerce` steps that give a step its `KU` premises**: one for each `KU` premise whose
term no step of `acc` concluded `KU` of. -/
@[expose] def coerceMissing (acc : GDetailedTrace Sig) (st : GStep Sig) : GDetailedTrace Sig :=
  (st.lawfulRule.rule.premises.filterMap kuArg?).filterMap fun p =>
    if kuConcludedIn acc (registry.theory.normTerm (p.eval st.valuation)) then none
    else some (coerceStep registry (registry.theory.normTerm (p.eval st.valuation)))

end Answer
end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff destruction?_spec readsKD readsKD_of_mem kuArg?_eq_some coverRule? coverRule?_spec covers_spec walkFuel not_kd_of_readsKD_false)
open Tamalean.Engine.DeconstructionFirst (destruction? kuArg?)
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Answer
variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]

/-- **A pattern is at least as large as each pattern that occurs in it.** -/
theorem GTermPattern.sizeOf_le_of_occursIn {TSig : GTermSignature} {sub : GTermPattern TSig} :
    ∀ p : GTermPattern TSig, sub.occursIn p = true → sizeOf sub ≤ sizeOf p := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar i =>
      intro h
      obtain rfl : sub = .metaVar i := by simpa [GTermPattern.occursIn] using h
      exact Nat.le_refl _
  | fresh n =>
      intro h
      obtain rfl : sub = .fresh n := by simpa [GTermPattern.occursIn] using h
      exact Nat.le_refl _
  | const c =>
      intro h
      obtain rfl : sub = .const c := by simpa [GTermPattern.occursIn] using h
      exact Nat.le_refl _
  | func f args ih =>
      intro h
      rw [GTermPattern.occursIn, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | h
      · exact Nat.le_refl _
      · suffices hl : ∀ ps : List (GTermPattern TSig), (∀ q ∈ ps, q ∈ args) →
            GTermPattern.occursInList sub ps = true → sizeOf sub ≤ sizeOf (GTermPattern.func f args) from
          hl args (fun _ h => h) h
        intro ps
        induction ps with
        | nil => intro _ h; simp [GTermPattern.occursInList] at h
        | cons q ps ihps =>
            intro hsub h
            rw [GTermPattern.occursInList, Bool.or_eq_true] at h
            rcases h with h | h
            · have hq := hsub q (by simp)
              have h1 := ih q hq h
              have h2 := List.sizeOf_lt_of_mem hq
              rw [GTerm.func.sizeOf_spec]
              omega
            · exact ihps (fun r hr => hsub r (by simp [hr])) h

end Answer
end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

open Tamalean.Metatheory.KnowledgeInvariant Tamalean.Engine.KnowledgeInvariant
open Tamalean.Metatheory.DeconstructionFirst (kuConcludedIn kdConcludedIn ku_mem_iff kd_mem_iff destruction?_spec readsKD readsKD_of_mem kuArg?_eq_some coverRule? coverRule?_spec covers_spec walkFuel not_kd_of_readsKD_false)
open Tamalean.Engine.DeconstructionFirst (destruction? kuArg?)
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Answer

variable (registry : GRuleRegistry Sig) [RegistryCarrier registry]

/-- **The rule a destruction is moved onto**, when the new run has its carrier only as `KU`:
the walk down the carrier (`walkOk`), from the `KD` premise `p` with the `KU` premises `keys`,
for the conclusion `KD ρ` at the valuation `v`.  The rule that covers the destruction one level
down, once the run has its `KD` premise (or it has none); otherwise the walk goes one level
further down.  `none` where the conclusion's term is known: it is the argument on the path, or
a `KU` premise one level down. -/
@[expose] def rebaseOnto (acc : GDetailedTrace Sig) (v : Sig.TermValuation) (ρ : Sig.GTermPattern) :
    Nat → Sig.GTermPattern → List Sig.GTermPattern → Option (GLawfulProtocolRule Sig)
  | 0, _, _ => none
  | n + 1, p, keys =>
      match p with
      | .func _ cs =>
          match cs.findIdx? (ρ.occursIn ·) with
          | some i =>
              match cs[i]? with
              | some q =>
                  if decide (q = ρ) || (keys ++ cs.eraseIdx i).contains ρ then none
                  else
                    match coverRule? registry.rules q (keys ++ cs.eraseIdx i) ρ with
                    | some lr =>
                        if !readsKD lr.rule ||
                            kdConcludedIn acc (registry.theory.normTerm (q.eval v)) then some lr
                        else rebaseOnto acc v ρ n q (keys ++ cs.eraseIdx i)
                    | none => none
              | none => none
          | none => none
      | _ => none

/-- **The walk from a destruction's conclusion to itself returns no rule**: the conclusion occurs
in none of its own arguments. -/
theorem rebaseOnto_self (acc : GDetailedTrace Sig) (v : Sig.TermValuation)
    (ρ : Sig.GTermPattern) : ∀ (n : Nat) (keys : List Sig.GTermPattern),
      rebaseOnto registry acc v ρ n ρ keys = none
  | 0, _ => rfl
  | n + 1, keys => by
      cases ρ with
      | func f cs =>
          have hnone : cs.findIdx? ((GTermPattern.func f cs).occursIn ·) = none := by
            rw [List.findIdx?_eq_none_iff]
            intro c hc
            cases hocc : (GTermPattern.func f cs).occursIn c with
            | false => rfl
            | true =>
                have h1 := GTermPattern.sizeOf_le_of_occursIn c hocc
                have h2 := List.sizeOf_lt_of_mem hc
                rw [GTerm.func.sizeOf_spec] at h1
                omega
          simp only [rebaseOnto, hnone]
      | metaVar _ | fresh _ | const _ => rfl

variable {registry}

/-- What `skippable` says of a step of the registry's theory. -/
theorem skippable_iff {acc : GDetailedTrace Sig} {st : GStep Sig}
    (hth : st.theory = registry.theory) :
    skippable registry acc st = true ↔ (∀ a ∈ st.label, a.isKU = true) ∧
      ∀ f ∈ st.conclusion, ∃ u, (f = GFact.KU u ∨ f = GFact.KD u) ∧ knownIn acc u = true := by
  have hC : ∀ C : GFactPattern Sig,
      (match C with
        | .KU p | .KD p => knownIn acc (registry.theory.normTerm (p.eval st.valuation))
        | _ => false) = true ↔
      ∃ u, (C.evalT st.theory st.valuation = GFact.KU u ∨
        C.evalT st.theory st.valuation = GFact.KD u) ∧ knownIn acc u = true := by
    intro C
    rw [hth]
    cases C <;> simp [evalT_KU, evalT_KD, evalT_In, evalT_Out, evalT_Fr, evalT_ProtoFact]
  simp only [skippable, Bool.and_eq_true, List.all_eq_true, GStep.label, GStep.conclusion,
    Multiset.mem_coe, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    GActionPattern.evalT_isKU]
  exact and_congr Iff.rfl (forall₂_congr fun C _ => hC C)

/-- A `KU` premise of a step is the instance of a `KU` premise pattern. -/
theorem mem_premise_KU {st : GStep Sig} {u : Sig.GTerm} :
    GFact.KU u ∈ st.premise ↔ ∃ p ∈ st.lawfulRule.rule.premises.filterMap kuArg?,
      st.theory.normTerm (p.eval st.valuation) = u := by
  rw [GStep.mem_premise]
  constructor
  · rintro ⟨C, hC, he⟩
    obtain ⟨p, rfl, hp⟩ := DeconstructionFirst.evalT_eq_KU.mp he
    exact ⟨p, List.mem_filterMap.mpr ⟨_, hC, rfl⟩, hp⟩
  · rintro ⟨p, hp, he⟩
    obtain ⟨C, hC, hCp⟩ := List.mem_filterMap.mp hp
    rw [kuArg?_eq_some.mp hCp] at hC
    exact ⟨_, hC, DeconstructionFirst.evalT_eq_KU.mpr ⟨p, rfl, he⟩⟩

/-- **The `coerce` steps extend the run** to one that has `KU` of every `KU` premise of the
step, when the run knows their terms. -/
theorem coerceMissing_extends {D : TheoryDeduction Sig}
    (hco : AttackerRules.coerce Sig ∈ registry.rules) {acc : GDetailedTrace Sig}
    {t : GState Sig} (hacc : GSteps registry initialState acc t) (hcrit : normalDeduction D acc)
    {st : GStep Sig} (hth : st.theory = registry.theory)
    (hknown : ∀ u, GFact.KU u ∈ st.premise → Known t u) :
    ∃ t₁, Extends registry D acc t (coerceMissing registry acc st) t₁ ∧
      ∀ u, GFact.KU u ∈ st.premise → GFact.KU u ∈ t₁.persistent := by
  have key : ∀ (l : List Sig.GTermPattern),
      (∀ p ∈ l, Known t (registry.theory.normTerm (p.eval st.valuation))) →
      ∀ (acc' : GDetailedTrace Sig) (t₀ : GState Sig), normalDeduction D acc' →
        t.persistent ⊆ t₀.persistent →
        ∃ t₁, Extends registry D acc' t₀ (l.filterMap fun p =>
            if kuConcludedIn acc (registry.theory.normTerm (p.eval st.valuation)) then none
            else some (coerceStep registry (registry.theory.normTerm (p.eval st.valuation)))) t₁ ∧
          ∀ p ∈ l, GFact.KU (registry.theory.normTerm (p.eval st.valuation)) ∈ t₁.persistent := by
    intro l
    induction l with
    | nil => intro _ acc' t₀ hc _; exact ⟨t₀, Extends.refl hc t₀, by simp⟩
    | cons p l ih =>
        intro hl acc' t₀ hc hsub
        have hl' := fun q hq => hl q (List.mem_cons_of_mem _ hq)
        by_cases hk : kuConcludedIn acc (registry.theory.normTerm (p.eval st.valuation)) = true
        · obtain ⟨t₁, ext, hall⟩ := ih hl' acc' t₀ hc hsub
          refine ⟨t₁, by simpa [List.filterMap_cons, hk] using ext, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ext.le.2 (hsub ((ku_mem_iff hacc).mpr hk))
          · exact hall q hq
        · have hKD : GFact.KD (registry.theory.normTerm (p.eval st.valuation)) ∈ t₀.persistent := by
            rcases hl p (List.mem_cons_self ..) with h | h
            · exact absurd ((ku_mem_iff hacc).mp h) hk
            · exact hsub h
          obtain ⟨t₀', ext₀, hKU⟩ := Extends.coerce (D := D) hco hc
            (registry.theory.normTerm_idempotent _) hKD
          obtain ⟨t₁, ext, hall⟩ := ih hl' _ t₀' ext₀.criterion
            (fun _ h => ext₀.le.2 (hsub h))
          refine ⟨t₁, by simpa [List.filterMap_cons, hk] using ext₀.trans ext, fun q hq => ?_⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ext.le.2 hKU
          · exact hall q hq
  obtain ⟨t₁, ext, hall⟩ := key _ (fun p hp => by
    have := hknown _ (mem_premise_KU.mpr ⟨p, hp, rfl⟩)
    rwa [hth] at this) acc t hcrit (fun _ h => h)
  refine ⟨t₁, ext, fun u hu => ?_⟩
  obtain ⟨p, hp, rfl⟩ := mem_premise_KU.mp hu
  rw [hth]
  exact hall p hp

end Answer

namespace NormalDeduction
open Tamalean.Engine.NormalDeduction

/-- **What answers a step of the original trace**, from the new run `acc` built so far, for the
theory symbols `inT`, the union symbols `unions` and the block of the theory's closure.  Data: it
is defined for every registry, and is the answer `answerWith_spec` is about for a block the
closure states. -/
@[expose] def answerWith (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (inT : Sig.FunSym → Bool) (unions : List Sig.FunSym)
    (block : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig)
    (acc : GDetailedTrace Sig) (st : GStep Sig) : GDetailedTrace Sig :=
  if skippable registry acc st then []
  else
    match theorySymbol? inT st with
    | some g => block acc g ((constructionArgs st.valuation g).map registry.theory.normTerm)
    | none =>
        match destruction? st.lawfulRule.rule with
        | some (c, keys, ρ) =>
            if kdConcludedIn acc (registry.theory.normTerm (c.eval st.valuation)) then
              coerceMissing registry acc st ++ [st]
            else
              match unions.find? fun u =>
                  decide (st.lawfulRule.rule = AttackerRules.kdUnionRule Sig u) with
              | some u => unionAnswer registry u acc (registry.theory.normTerm (st.valuation ⟨0⟩))
              | none =>
                  match rebaseOnto registry acc st.valuation ρ walkFuel c keys with
                  | some lr =>
                      coerceMissing registry acc { st with lawfulRule := lr } ++
                        [{ st with lawfulRule := lr }]
                  | none => []
        | none => coerceMissing registry acc st ++ [st]

/-- **The elimination, as a function**: a fold over the trace that keeps the new trace built so
far.  Each step's answer is appended without the steps that would derive known knowledge
again. -/
@[expose] def eliminateWith (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (inT : Sig.FunSym → Bool) (unions : List Sig.FunSym)
    (block : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig)
    (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  dt.foldl (fun acc st => appendNew acc (answerWith registry inT unions block acc st)) []

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] (hr : Requirements registry)
  {blk : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig}
  (hb : TheoryClosure.Spec registry hr.deduction blk)

/-- What answers a step, for a registry with the requirements. -/
noncomputable def answer (acc : GDetailedTrace Sig) (st : GStep Sig) : GDetailedTrace Sig :=
  answerWith registry hr.deduction.inT hr.unions hr.closure.block acc st

/-- **The elimination** of a registry with the requirements. -/
@[expose] noncomputable def eliminate (dt : GDetailedTrace Sig) : GDetailedTrace Sig :=
  eliminateWith registry hr.deduction.inT hr.unions hr.closure.block dt

@[simp] theorem eliminate_nil : eliminate hr [] = [] := rfl

theorem eliminate_snoc (dt : GDetailedTrace Sig) (st : GStep Sig) :
    eliminate hr (dt ++ [st]) = appendNew (eliminate hr dt) (answer hr (eliminate hr dt) st) := by
  simp [eliminate, eliminateWith, answer, List.foldl_append]

theorem eliminateWith_snoc (inT : Sig.FunSym → Bool) (unions : List Sig.FunSym)
    (block : GDetailedTrace Sig → Sig.FunSym → List Sig.GTerm → GDetailedTrace Sig)
    (dt : GDetailedTrace Sig) (st : GStep Sig) :
    eliminateWith registry inT unions block (dt ++ [st]) =
      appendNew (eliminateWith registry inT unions block dt)
        (answerWith registry inT unions block (eliminateWith registry inT unions block dt) st) := by
  simp [eliminateWith, List.foldl_append]

section Spec

variable {acc : GDetailedTrace Sig} {s s' t : GState Sig} {st : GStep Sig}

include hr in
/-- **The same step, after the `coerce`s of its `KU` premises, answers a step outside the
theory** whose `KD` premises the new run has. -/
theorem sameStep_spec (hacc : GSteps registry initialState acc t)
    (hcrit : normalDeduction hr.deduction acc) (hst : GTransition registry s st s')
    (ha : Answers s t) (hout : OutsideTheory hr.deduction st)
    (hkd : ∀ u, GFact.KD u ∈ st.premise → GFact.KD u ∈ t.persistent) :
    ∃ t', GSteps registry t (coerceMissing registry acc st ++ [st]) t' ∧ Answers s' t' ∧
      normalDeduction hr.deduction (acc ++ (coerceMissing registry acc st ++ [st])) ∧
      (coerceMissing registry acc st ++ [st]).kuFreeLabels = GDetailedTrace.kuFreeLabels [st] := by
  obtain ⟨t₁, ext, hKU⟩ := coerceMissing_extends (D := hr.deduction) hr.normal.coerce_mem hacc
    hcrit hst.theory_eq fun u hu => ha.2.2 u (.inl (hst.persistent_premise hu rfl))
  obtain ⟨t', htr, ha'⟩ := (ha.mono ext.le).same_step hst (fun f hf hp => by
    cases f with
    | KU u => exact hKU u hf
    | KD u => exact ext.le.2 (hkd u hf)
    | In _ | Out _ | Fr _ => simp at hp
    | K _ | ProtoFact _ _ => exact ext.le.2 (ha.2.1 _ (hst.persistent_premise hf hp) rfl rfl))
  refine ⟨t', ext.run.append (GSteps.single htr), ha', ?_, ?_⟩
  · rw [← List.append_assoc]
    exact normalDeduction_snoc_outside hr.notFollows_spec ext.criterion hout
  · rw [GDetailedTrace.kuFreeLabels_append, GDetailedTrace.kuFreeLabels_eq_nil_of_ku ext.silent,
      List.nil_append]

include hr in
/-- **What the walk gives**, for a property `K` of terms that every term with `KU` in the state
has.  On a run that meets the criterion, for a pattern `p` with a closed walk whose instance the
run has only as `KU`, and keys whose instances have `K`: where the walk returns no rule, the
instance of `ρ` has `K`; where it returns a rule, that is a rule of the registry with the one
conclusion `KD ρ`, no action and no side condition, no deconstruction rule of a theory symbol,
whose `KD` premise the run has and whose `KU` premises have `K`. -/
theorem rebaseOnto_spec_with (hacc : GSteps registry initialState acc t)
    (hcrit : normalDeduction hr.deduction acc) (K : Sig.GTerm → Prop)
    (hK : ∀ u, GFact.KU u ∈ t.persistent → K u) {v : Sig.TermValuation}
    {ρ : Sig.GTermPattern} :
    ∀ (n : Nat) (p : Sig.GTermPattern) (keys : List Sig.GTermPattern),
      walkOk registry hr.deduction.inT ρ n p keys = true →
      GFact.KU (registry.theory.normTerm (p.eval v)) ∈ t.persistent →
      GFact.KD (registry.theory.normTerm (p.eval v)) ∉ t.persistent →
      (∀ k ∈ keys, K (registry.theory.normTerm (k.eval v))) →
      (rebaseOnto registry acc v ρ n p keys = none →
        K (registry.theory.normTerm (ρ.eval v))) ∧
      ∀ lr, rebaseOnto registry acc v ρ n p keys = some lr →
        lr ∈ registry.rules ∧ lr.rule.actions = [] ∧ lr.rule.sideConditions = [] ∧
        lr.rule.conclusions = [.KD ρ] ∧
        (theoryDeconstruction? hr.deduction.inT lr.rule).isNone = true ∧
        ∀ P ∈ lr.rule.premises,
          (∃ q, P = .KD q ∧ GFact.KD (registry.theory.normTerm (q.eval v)) ∈ t.persistent) ∨
            ∃ k, P = .KU k ∧ K (registry.theory.normTerm (k.eval v)) := by
  intro n
  induction n with
  | zero => intro p keys hw; simp [walkOk] at hw
  | succ n ih =>
    intro p keys hw hku hkd hkeys
    obtain ⟨f, cs, i, q, rfl, hf, hi, hq, hcase⟩ := walkOk_succ hw
    have hqcs : q ∈ cs := List.mem_of_getElem? hq
    -- the carrier was built from its arguments, which are known by construction
    rw [GTermPattern.eval_func, registry.theory.argwise_sound f hf, List.map_map] at hku hkd
    have hcs : ∀ c ∈ cs, GFact.KU (registry.theory.normTerm (c.eval v)) ∈ t.persistent :=
      fun c hc => ku_only_argwise hr.normal hacc
        (hr.normalConstruction_of_normalDeduction ⟨t, hacc⟩ hcrit) hku hkd hf _
        (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have hkeys' : ∀ k ∈ keys ++ cs.eraseIdx i, K (registry.theory.normTerm (k.eval v)) := by
      intro k hk
      rcases List.mem_append.mp hk with hk | hk
      · exact hkeys k hk
      · exact hK _ (hcs k (List.mem_of_mem_eraseIdx hk))
    simp only [rebaseOnto, hi, hq]
    by_cases hdone : (decide (q = ρ) || (keys ++ cs.eraseIdx i).contains ρ) = true
    · -- the conclusion's term is the argument on the path, or a `KU` premise one level down
      rw [ite_eq_left hdone]
      refine ⟨fun _ => ?_, fun lr h => by cases h⟩
      rcases Bool.or_eq_true _ _ ▸ hdone with hqρ | hmem
      · rw [← of_decide_eq_true hqρ]
        exact hK _ (hcs q hqcs)
      · exact hkeys' ρ (List.contains_iff_mem.mp hmem)
    · rw [ite_eq_right hdone]
      rcases hcase with hqρ | hρk | ⟨lr, hlr, hnone, hw'⟩
      · exact absurd (by rw [decide_eq_true hqρ, Bool.true_or]) hdone
      · exact absurd (by rw [hρk, Bool.or_true]) hdone
      · obtain ⟨hmem, hcv⟩ := coverRule?_spec hlr
        obtain ⟨ha, hsc, hcc, hprem⟩ := covers_spec hcv
        simp only [hlr]
        by_cases hfire : (!readsKD lr.rule ||
            kdConcludedIn acc (registry.theory.normTerm (q.eval v))) = true
        · -- the covering rule fires
          rw [ite_eq_left hfire]
          refine ⟨fun h => (by cases h), fun lr' h => ?_⟩
          cases h
          refine ⟨hmem, ha, hsc, hcc, hnone, fun P hP => ?_⟩
          rcases hprem P hP with rfl | ⟨k, hk, rfl⟩
          · refine .inl ⟨q, rfl, ?_⟩
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hfire
            rcases hfire with hno | hk
            · exact absurd hP (not_kd_of_readsKD_false hno)
            · exact (kd_mem_iff hacc).mpr hk
          · exact .inr ⟨k, rfl, hkeys' k hk⟩
        · -- the argument on the path is known only by construction too: one level further down
          rw [ite_eq_right hfire]
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_true,
            Bool.not_eq_false] at hfire
          exact ih q _ hw' (hcs q hqcs) (fun h => by
            rw [(kd_mem_iff hacc).mp h] at hfire
            exact absurd hfire.2 (by simp)) hkeys'

include hr in
/-- **What the walk gives.**  On a run that meets the criterion, for a pattern `p` with a closed
walk whose instance the run has only as `KU`, and keys whose instances it knows: where the walk
returns no rule, the instance of `ρ` is known; where it returns a rule, that is a rule of the
registry with the one conclusion `KD ρ`, no action and no side condition, no deconstruction rule
of a theory symbol, whose `KD` premise the run has and whose `KU` premises it knows. -/
theorem rebaseOnto_spec (hacc : GSteps registry initialState acc t)
    (hcrit : normalDeduction hr.deduction acc) {v : Sig.TermValuation} {ρ : Sig.GTermPattern}
    (n : Nat) (p : Sig.GTermPattern) (keys : List Sig.GTermPattern)
    (hw : walkOk registry hr.deduction.inT ρ n p keys = true)
    (hku : GFact.KU (registry.theory.normTerm (p.eval v)) ∈ t.persistent)
    (hkd : GFact.KD (registry.theory.normTerm (p.eval v)) ∉ t.persistent)
    (hkeys : ∀ k ∈ keys, Known t (registry.theory.normTerm (k.eval v))) :
    (rebaseOnto registry acc v ρ n p keys = none →
        Known t (registry.theory.normTerm (ρ.eval v))) ∧
      ∀ lr, rebaseOnto registry acc v ρ n p keys = some lr →
        lr ∈ registry.rules ∧ lr.rule.actions = [] ∧ lr.rule.sideConditions = [] ∧
        lr.rule.conclusions = [.KD ρ] ∧
        (theoryDeconstruction? hr.deduction.inT lr.rule).isNone = true ∧
        ∀ P ∈ lr.rule.premises,
          (∃ q, P = .KD q ∧ GFact.KD (registry.theory.normTerm (q.eval v)) ∈ t.persistent) ∨
            ∃ k, P = .KU k ∧ Known t (registry.theory.normTerm (k.eval v)) :=
  rebaseOnto_spec_with hr hacc hcrit (Known t) (fun _ h => .inl h) n p keys hw hku hkd hkeys

include hb in
/-- **The answer of a step simulates it**, with any block the theory's closure states: it runs
from the new run's state to one that answers the state the step leads to, the new run with it
meets the criterion, and it has the step's labels apart from `KU` actions. -/
theorem answerWith_spec (hacc : GSteps registry initialState acc t)
    (hcrit : normalDeduction hr.deduction acc) (honce : DerivedOnce acc)
    (hst : GTransition registry s st s') (ha : Answers s t) :
    ∃ t', GSteps registry t (answerWith registry hr.deduction.inT hr.unions blk acc st) t' ∧
      Answers s' t' ∧
      normalDeduction hr.deduction
        (acc ++ answerWith registry hr.deduction.inT hr.unions blk acc st) ∧
      (answerWith registry hr.deduction.inT hr.unions blk acc st).kuFreeLabels =
        GDetailedTrace.kuFreeLabels [st] := by
  have hth : st.theory = registry.theory := hst.theory_eq
  -- a step that concludes knowledge known in the new run, and logs only `KU`, needs no answer
  have skip : (∀ a ∈ st.label, a.isKU = true) →
      (∀ f ∈ st.conclusion, ∃ u, (f = GFact.KU u ∨ f = GFact.KD u) ∧ Known t u) →
      ∃ t', GSteps registry t [] t' ∧ Answers s' t' ∧ normalDeduction hr.deduction (acc ++ []) ∧
        GDetailedTrace.kuFreeLabels ([] : GDetailedTrace Sig) = GDetailedTrace.kuFreeLabels [st] :=
    fun hlab hconc => ⟨t, .refl t, ha.of_known_conclusions hst (.refl t) hconc, by simpa using hcrit,
      (GDetailedTrace.kuFreeLabels_singleton_eq_nil hlab).symm⟩
  unfold answerWith
  by_cases hskip : skippable registry acc st = true
  · rw [ite_eq_left hskip]
    obtain ⟨hlab, hconc⟩ := (skippable_iff hth).mp hskip
    exact skip hlab fun f hf => by
      obtain ⟨u, hu, hk⟩ := hconc f hf
      exact ⟨u, hu, (known_iff hacc).mpr hk⟩
  rw [ite_eq_right hskip]
  cases hsym : theorySymbol? hr.deduction.inT st with
  | some g =>
      -- a step at a theory symbol: the theory's closure
      obtain ⟨hgT, hrule⟩ := theorySymbol?_eq_some hsym
      have hgd : Sig.isDestructor g = false := hr.normal.not_destructor hgT
      -- what the step concludes, reads and logs, whichever of the two rules it is
      obtain ⟨hconc, hprem, hlab⟩ :
          (∀ f ∈ st.conclusion,
            f = GFact.KU (registry.theory.normTerm (.func g (constructionArgs st.valuation g))) ∨
            f = GFact.KD (registry.theory.normTerm (.func g (constructionArgs st.valuation g)))) ∧
          (∀ k < Sig.funArity g, Known s (registry.theory.normTerm (st.valuation ⟨k⟩))) ∧
          ∀ a ∈ st.label, a.isKU = true := by
        rcases hrule with hrule | ⟨i, -, hrule⟩
        · refine ⟨fun f hf => .inl ?_, fun k hk => .inl ?_, construction_label_isKU hrule⟩
          · rwa [construction_mem_conclusion hrule, hth] at hf
          · have := construction_mem_premise hrule hk
            rw [hth] at this
            exact hst.persistent_premise this rfl
        · refine ⟨fun f hf => .inr ?_, fun k hk => ?_, by simp [deconstruction_label hrule]⟩
          · rwa [deconstruction_mem_conclusion hrule, hth] at hf
          · have := deconstruction_mem_premise hrule hk
            rw [hth] at this
            split at this
            · exact .inr (hst.persistent_premise this rfl)
            · exact .inl (hst.persistent_premise this rfl)
      have hcongr : registry.theory.normTerm
          (.func g ((constructionArgs st.valuation g).map registry.theory.normTerm)) =
          registry.theory.normTerm (.func g (constructionArgs st.valuation g)) :=
        registry.theory.normFunc_congr g _ _ (by simp [registry.theory.normTerm_idempotent])
      have hnew : ¬ Known t (registry.theory.normTerm
          (.func g ((constructionArgs st.valuation g).map registry.theory.normTerm))) := by
        intro hk
        rw [hcongr] at hk
        exact hskip ((skippable_iff hth).mpr ⟨hlab, fun f hf =>
          ⟨_, hconc f hf, (known_iff hacc).mp hk⟩⟩)
      obtain ⟨t', ext, hknown⟩ := hb hacc hcrit honce hgT
        (by simp [constructionArgs])
        (fun a ha' => by
          simp only [constructionArgs, List.map_map, List.mem_map, List.mem_range,
            Function.comp_def] at ha'
          obtain ⟨k, hk, rfl⟩ := ha'
          exact ⟨registry.theory.normTerm_idempotent _, ha.2.2 _ (hprem k hk)⟩) hnew
      rw [hcongr] at hknown
      refine ⟨t', ext.run, ha.of_known_conclusions hst ext.le fun f hf => ⟨_, hconc f hf, hknown⟩,
        ext.criterion, ?_⟩
      rw [GDetailedTrace.kuFreeLabels_eq_nil_of_ku ext.silent,
        GDetailedTrace.kuFreeLabels_singleton_eq_nil hlab]
  | none =>
      have hout : OutsideTheory hr.deduction st := theorySymbol?_eq_none hsym
      cases hd : destruction? st.lawfulRule.rule with
      | some cρ =>
          -- a destruction: the same step where the new run has its carrier as `KD`
          obtain ⟨c, keys, ρ⟩ := cρ
          obtain ⟨hact, -, hconcl, hcmem, -, hkeys⟩ := destruction?_spec hd
          have hcprem : GFact.KD (registry.theory.normTerm (c.eval st.valuation)) ∈ st.premise :=
            GStep.mem_premise.mpr ⟨_, hcmem, by rw [hth, evalT_KD]⟩
          by_cases hk : kdConcludedIn acc (registry.theory.normTerm (c.eval st.valuation)) = true
          · simp only [hk, ↓reduceIte]
            refine sameStep_spec hr hacc hcrit hst ha hout fun u hu => ?_
            rw [← hth, (GStep.kd_of_destruction hd u).1.mp hu] at hk
            exact (kd_mem_iff hacc).mpr hk
          · -- the carrier is known only by construction: the walk down it
            simp only [hk, Bool.false_eq_true, ↓reduceIte]
            have hlab : ∀ a ∈ st.label, a.isKU = true := by
              intro a ha'; rw [GStep.label, hact] at ha'; simp at ha'
            have hconc : ∀ f ∈ st.conclusion,
                f = GFact.KD (registry.theory.normTerm (ρ.eval st.valuation)) := by
              intro f hf
              rwa [DeconstructionFirst.mem_conclusion_of_eq hconcl, hth, evalT_KD] at hf
            have hkd : GFact.KD (registry.theory.normTerm (c.eval st.valuation)) ∉ t.persistent :=
              fun h => hk ((kd_mem_iff hacc).mp h)
            have hku : GFact.KU (registry.theory.normTerm (c.eval st.valuation)) ∈ t.persistent := by
              rcases ha.2.2 _ (.inr (hst.persistent_premise hcprem rfl)) with h | h
              · exact h
              · exact absurd h hkd
            have hkeysK : ∀ k ∈ keys, Known t (registry.theory.normTerm (k.eval st.valuation)) := by
              intro k hk'
              refine ha.2.2 _ (.inl (hst.persistent_premise ?_ rfl))
              exact GStep.mem_premise.mpr ⟨_, hkeys k hk', by rw [hth, evalT_KU]⟩
            by_cases hfu : ∃ u, hr.unions.find?
                (fun u => decide (st.lawfulRule.rule = AttackerRules.kdUnionRule Sig u)) = some u
            · -- the deconstruction of a union symbol: the union's block
              obtain ⟨u, hfu⟩ := hfu
              rw [hfu]
              have hrule : st.lawfulRule.rule = AttackerRules.kdUnionRule Sig u := by
                simpa using List.find?_some hfu
              rw [hrule, destruction?_kdUnionRule] at hd
              obtain ⟨rfl, rfl, rfl⟩ : GTermPattern.func u [.metaVar ⟨0⟩, .metaVar ⟨1⟩] = c ∧
                  [] = keys ∧ GTermPattern.metaVar ⟨0⟩ = ρ := by simpa using hd
              obtain ⟨t', ext, hKU⟩ := unionAnswer_extends hr
                (hr.unions_sound u (List.mem_of_find?_eq_some hfu)) hacc hcrit
                (x := st.valuation ⟨0⟩) (y := st.valuation ⟨1⟩) (by simpa using hku)
              refine ⟨t', ext.run, ha.of_known_conclusions hst ext.le fun f hf =>
                ⟨_, .inr (hconc f hf), .inl (by simpa using hKU)⟩, ext.criterion, ?_⟩
              rw [GDetailedTrace.kuFreeLabels_eq_nil_of_ku ext.silent,
                GDetailedTrace.kuFreeLabels_singleton_eq_nil hlab]
            have hnu : ∀ u ∈ hr.unions, st.lawfulRule.rule ≠ AttackerRules.kdUnionRule Sig u := by
              intro u hu hru
              have hs : (hr.unions.find? fun u =>
                  decide (st.lawfulRule.rule = AttackerRules.kdUnionRule Sig u)).isSome :=
                List.find?_isSome.mpr ⟨u, hu, by simpa using hru⟩
              exact hfu (Option.isSome_iff_exists.mp hs)
            rw [List.find?_eq_none.mpr fun u hu h => hnu u hu (of_decide_eq_true h)]
            simp only []
            rcases hr.reader hst.rule_mem (readsKD_of_mem hcprem) hnu with
              hco | ⟨c', keys', ρ', hd', hwalk⟩
            · rw [hco] at hd; simp [destruction?, AttackerRules.coerce] at hd
            · rw [hd] at hd'
              obtain ⟨rfl, rfl, rfl⟩ : c = c' ∧ keys = keys' ∧ ρ = ρ' := by simpa using hd'
              rcases hwalk with rfl | hdec | hwalk
              · -- it concludes its own premise, which the run has as `KU`: the conclusion is known
                rw [rebaseOnto_self]
                exact skip hlab fun f hf => ⟨_, .inr (hconc f hf), .inl hku⟩
              · obtain ⟨⟨g, i⟩, hgi⟩ := Option.isSome_iff_exists.mp hdec
                obtain ⟨hg, hi, hrule⟩ := theoryDeconstruction?_eq_some hgi
                exact absurd hrule (hout.2 g i hg hi)
              · obtain ⟨hnone, hsome⟩ := rebaseOnto_spec hr hacc hcrit walkFuel c keys hwalk hku
                  hkd hkeysK
                cases hw : rebaseOnto registry acc st.valuation ρ walkFuel c keys with
                | none =>
                    -- the conclusion's term is known
                    exact skip hlab fun f hf => ⟨_, .inr (hconc f hf), hnone hw⟩
                | some lr =>
                    -- a deconstruction rule further down concludes it
                    obtain ⟨hmem, hla, hlsc, hlc, hlnone, hlprem⟩ := hsome lr hw
                    simp only []
                    have hprem' : ∀ f ∈ ({ st with lawfulRule := lr } : GStep Sig).premise,
                        (∃ u, f = GFact.KD u ∧ GFact.KD u ∈ t.persistent) ∨
                          ∃ u, f = GFact.KU u ∧ Known t u := by
                      intro f hf
                      obtain ⟨P, hP, rfl⟩ := GStep.mem_premise.mp hf
                      rcases hlprem P hP with ⟨q, rfl, hq⟩ | ⟨k, rfl, hk'⟩
                      · refine .inl ⟨_, ?_, hq⟩
                        show (GFactPattern.KD q).evalT st.theory st.valuation = _
                        rw [hth, evalT_KD]
                      · refine .inr ⟨_, ?_, hk'⟩
                        show (GFactPattern.KU k).evalT st.theory st.valuation = _
                        rw [hth, evalT_KU]
                    obtain ⟨t₁, ext, hKU⟩ := coerceMissing_extends (D := hr.deduction)
                      hr.normal.coerce_mem hacc hcrit (st := { st with lawfulRule := lr }) hth
                      (fun u hu => by
                        rcases hprem' _ hu with ⟨u', h, -⟩ | ⟨u', h, hk'⟩
                        · cases h
                        · cases h; exact hk')
                    obtain ⟨t₂, htr, hle₂, hc₂⟩ := fire_available registry
                      (st := { st with lawfulRule := lr }) hmem hth hlsc
                      (by
                        apply Multiset.filter_eq_nil.mpr
                        intro f hf
                        rcases hprem' f hf with ⟨u, rfl, -⟩ | ⟨u, rfl, -⟩ <;> simp)
                      (by
                        intro f hf
                        rcases hprem' f hf with ⟨u, rfl, h⟩ | ⟨u, rfl, -⟩
                        · exact ext.le.2 h
                        · exact hKU u hf)
                    have hout' : OutsideTheory hr.deduction
                        ({ st with lawfulRule := lr } : GStep Sig) := by
                      refine ⟨fun g _ hrule => ?_, fun g i hg hi hrule => ?_⟩
                      · have := congrArg GProtocolRule.conclusions hrule
                        change lr.rule.conclusions = _ at this
                        simp [hlc, AttackerRules.kuApplyRule] at this
                      · have := theoryDeconstruction?_isSome hg hi hrule
                        change (theoryDeconstruction? hr.deduction.inT lr.rule).isSome = true at this
                        rw [Option.isNone_iff_eq_none.mp hlnone] at this
                        cases this
                    have hlab' : ∀ a ∈ ({ st with lawfulRule := lr } : GStep Sig).label,
                        a.isKU = true := by
                      intro a ha'
                      obtain ⟨A, hA, -⟩ := GStep.mem_label.mp ha'
                      have hA' : A ∈ lr.rule.actions := hA
                      rw [hla] at hA'
                      cases hA'
                    have hKDρ : GFact.KD (registry.theory.normTerm (ρ.eval st.valuation)) ∈
                        t₂.persistent := by
                      refine hc₂ _ (GStep.mem_conclusion.mpr ⟨.KD ρ, ?_, ?_⟩) rfl
                      · show GFactPattern.KD ρ ∈ lr.rule.conclusions
                        rw [hlc]
                        exact List.mem_singleton_self _
                      · show (GFactPattern.KD ρ).evalT st.theory st.valuation = _
                        rw [hth, evalT_KD]
                    refine ⟨t₂, ext.run.append (GSteps.single htr),
                      ha.of_known_conclusions hst (ext.le.trans hle₂) fun f hf =>
                        ⟨_, .inr (hconc f hf), .inr hKDρ⟩, ?_, ?_⟩
                    · rw [← List.append_assoc]
                      exact normalDeduction_snoc_outside hr.notFollows_spec
                        ext.criterion hout'
                    · rw [GDetailedTrace.kuFreeLabels_append,
                        GDetailedTrace.kuFreeLabels_eq_nil_of_ku ext.silent, List.nil_append,
                        GDetailedTrace.kuFreeLabels_singleton_eq_nil hlab',
                        GDetailedTrace.kuFreeLabels_singleton_eq_nil hlab]
      | none =>
          -- any other step reads no `KD`: the same step
          simp only []
          refine sameStep_spec hr hacc hcrit hst ha hout fun u hu => ?_
          exfalso
          rcases hr.reader hst.rule_mem (readsKD_of_mem hu)
              (fun u _ hru => by rw [hru, destruction?_kdUnionRule] at hd; cases hd) with
            hco | ⟨c, keys, ρ, hd', -⟩
          · -- a `coerce` concludes what it reads: it would have been left out
            refine hskip ((skippable_iff hth).mpr ⟨coerce_label_isKU hco, fun f hf => ?_⟩)
            rw [coerce_mem_conclusion hco] at hf
            refine ⟨_, .inl hf, (known_iff hacc).mp (ha.2.2 _ (.inr ?_))⟩
            exact hst.persistent_premise (coerce_mem_premise hco) rfl
          · rw [hd] at hd'; cases hd'

end Spec

/-! ## The simulation, and the theorems -/

include hb in
/-- **The simulation**, with any block the theory's closure states.  The elimination of a run from
the initial state is a run from the initial state, to a state that answers the original's; it
meets the criterion, derives no knowledge twice, and has the original's labels apart from `KU`
actions. -/
theorem eliminateWith_simulates {dt : GDetailedTrace Sig} {s : GState Sig}
    (h : GSteps registry initialState dt s) :
    ∃ t, GSteps registry initialState (eliminateWith registry hr.deduction.inT hr.unions blk dt) t ∧
      Answers s t ∧
      normalDeduction hr.deduction (eliminateWith registry hr.deduction.inT hr.unions blk dt) ∧
      DerivedOnce (eliminateWith registry hr.deduction.inT hr.unions blk dt) ∧
      (eliminateWith registry hr.deduction.inT hr.unions blk dt).kuFreeLabels =
        dt.kuFreeLabels := by
  induction h with
  | refl => exact ⟨initialState, .refl _, Answers.refl _, normalDeduction_nil, derivedOnce_nil, rfl⟩
  | @ext _ _ dt st _ hlast ih =>
      obtain ⟨t, hacc, ha, hcrit, honce, hlab⟩ := ih
      obtain ⟨t', hrun, ha', hcrit', hlab'⟩ := answerWith_spec hr hb hacc hcrit honce hlast ha
      obtain ⟨u, hu, hle⟩ := appendNew_runs hacc hrun
      rw [eliminateWith_snoc]
      refine ⟨u, hu, ha'.mono hle, hcrit'.sublist (appendNew_sublist _ _), honce.appendNew _, ?_⟩
      rw [kuFreeLabels_appendNew, hlab, hlab', GDetailedTrace.kuFreeLabels_append]

/-- **The simulation**: that of the block the requirements' closure has. -/
theorem eliminate_simulates {dt : GDetailedTrace Sig} {s : GState Sig}
    (h : GSteps registry initialState dt s) :
    ∃ t, GSteps registry initialState (eliminate hr dt) t ∧ Answers s t ∧
      normalDeduction hr.deduction (eliminate hr dt) ∧ DerivedOnce (eliminate hr dt) ∧
      (eliminate hr dt).kuFreeLabels = dt.kuFreeLabels :=
  eliminateWith_simulates hr hr.closure.spec h

include hb in
/-- The elimination keeps a trace a trace of the registry. -/
theorem eliminateWith_traces {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    registry.DetailedTraces (eliminateWith registry hr.deduction.inT hr.unions blk dt) :=
  let ⟨_, hs⟩ := htr
  let ⟨t, ht, _⟩ := eliminateWith_simulates hr hb hs
  ⟨t, ht⟩

include hb in
/-- **The elimination keeps the labels** that are no `KU` actions, in order. -/
theorem kuFreeLabels_eliminateWith {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    (eliminateWith registry hr.deduction.inT hr.unions blk dt).kuFreeLabels = dt.kuFreeLabels :=
  let ⟨_, hs⟩ := htr
  (eliminateWith_simulates hr hb hs).choose_spec.2.2.2.2

include hb in
/-- **The elimination keeps a trace valid.** -/
theorem eliminateWith_valid {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) :
    registry.ValidTrace (eliminateWith registry hr.deduction.inT hr.unions blk dt) :=
  hv.of_kuFreeLabels (eliminateWith_traces hr hb hv.1) (kuFreeLabels_eliminateWith hr hb hv.1)

include hb in
/-- **The elimination's result meets the criterion.** -/
theorem eliminateWith_criterion {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    normalDeduction hr.deduction (eliminateWith registry hr.deduction.inT hr.unions blk dt) :=
  let ⟨_, hs⟩ := htr
  (eliminateWith_simulates hr hb hs).choose_spec.2.2.1

include hb in
/-- The elimination's result derives no `KU` and no `KD` fact twice. -/
theorem eliminateWith_derivedOnce {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    DerivedOnce (eliminateWith registry hr.deduction.inT hr.unions blk dt) :=
  let ⟨_, hs⟩ := htr
  (eliminateWith_simulates hr hb hs).choose_spec.2.2.2.1

include hb in
/-- The elimination's result meets normal construction's criterion too. -/
theorem eliminateWith_normalConstruction {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) :
    normalConstructionCriterion hr.normal.inT
      (eliminateWith registry hr.deduction.inT hr.unions blk dt) :=
  hr.normalConstruction_of_normalDeduction (eliminateWith_traces hr hb htr)
    (eliminateWith_criterion hr hb htr)

/-- The elimination keeps a trace a trace of the registry. -/
theorem eliminate_traces {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    registry.DetailedTraces (eliminate hr dt) :=
  eliminateWith_traces hr hr.closure.spec htr

/-- **The elimination keeps the labels** that are no `KU` actions, in order. -/
theorem kuFreeLabels_eliminate {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    (eliminate hr dt).kuFreeLabels = dt.kuFreeLabels :=
  kuFreeLabels_eliminateWith hr hr.closure.spec htr

/-- **The elimination keeps a trace valid.** -/
theorem eliminate_valid {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt) :
    registry.ValidTrace (eliminate hr dt) :=
  eliminateWith_valid hr hr.closure.spec hv

/-- **The elimination's result meets the criterion.** -/
theorem eliminate_criterion {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    normalDeduction hr.deduction (eliminate hr dt) :=
  eliminateWith_criterion hr hr.closure.spec htr

/-- The elimination's result derives no `KU` and no `KD` fact twice. -/
theorem eliminate_derivedOnce {dt : GDetailedTrace Sig} (htr : registry.DetailedTraces dt) :
    DerivedOnce (eliminate hr dt) :=
  eliminateWith_derivedOnce hr hr.closure.spec htr

/-- The elimination's result meets normal construction's criterion too. -/
theorem eliminate_normalConstruction {dt : GDetailedTrace Sig}
    (htr : registry.DetailedTraces dt) :
    normalConstructionCriterion hr.normal.inT (eliminate hr dt) :=
  eliminateWith_normalConstruction hr hr.closure.spec htr

end NormalDeduction

end Tamalean.Metatheory
