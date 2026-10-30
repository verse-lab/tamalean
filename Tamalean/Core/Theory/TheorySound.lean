module

public import Tamalean.Engine.Theory.Theory
public import Tamalean.Core.Theory.ClashSound
public import Tamalean.Core.Theory.ClashGatedSound
public import Tamalean.Core.Theory.ACNormalizeSpec
public import Tamalean.Core.Theory.NormalizationSpecSound
public import Tamalean.Core.Theory.FreshSubstSound

/-!
# A protocol's equational theory: the proofs

The laws of the theory carrier (`GTheory`) and the carriers built on the AC engine and on a
normalizer (`GTheory.ofACSpec`, `ofNormalizer`), with the payoff of normalizing at fact level.  The
code they are about is in `Theory.lean`.
-/

@[expose] public section

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-! A universally sound fallback clash test.  Without any algebra-specific
shape laws, only two closed terms can safely be separated by normalization;
open structured patterns conservatively return `false`. -/

theorem GTermPattern.clashNormalized_sound (nrm : GTerm TSig → GTerm TSig)
    {p q : GTermPattern TSig} (h : p.clashNormalized nrm q = true) :
    ∀ tv tv', nrm (p.eval tv) ≠ nrm (q.eval tv') := by
  cases p <;> cases q <;> simp [clashNormalized] at h ⊢ <;> exact fun _ _ => h

/-! ## The theory carrier -/

/-- The strong law implies the weak one. -/
theorem NormFreshOccurs.of_not_fresh {TSig : GTermSignature} {nrm : GTerm TSig → GTerm TSig}
    (h : NormFuncNotFresh nrm) : NormFreshOccurs nrm := by
  intro f args n hn
  exact absurd (hn ▸ (trivial : (GTerm.fresh n : GTerm TSig).IsFresh)) (h f args)

/-- Every equation an `AC.ACSpec` denotes is between applications over metavariables: no fresh
name occurs. -/
theorem AC.ACSpec.equations_freshFree {TSig : GTermSignature} (A : AC.ACSpec TSig) :
    A.equations.freshFree = true := by
  rw [AC.ACSpec.equations, Normalization.Equations.freshFree, List.all_eq_true]
  intro e he
  rw [List.mem_flatMap] at he
  obtain ⟨d, _, hd⟩ := he
  simp only [AC.SpineDecl.equations, Spine.swapEq, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl <;> rfl

end Tamalean.Core

namespace Tamalean.Core.AC

variable {TSig : GTermSignature}

/-- A subterm of a canonical term is canonical. -/
theorem canon_of_subterm (A : ACSpec TSig) {u t : GTerm TSig} (hsub : u.IsSubterm t)
    (ht : Canon A t) : Canon A u := by
  induction hsub with
  | refl => exact ht
  | func ha _ ih => exact ih (((canon_func A _ _).mp ht).1 _ ha)

/-- **The subterm law of the AC engine**: a subterm of a normal form is a normal form. -/
theorem acNorm_subtermNormal (A : ACSpec TSig) : SubtermNormal (acNorm A) :=
  fun _ _ ht hsub => canon_norm_eq A _ (canon_of_subterm A hsub (canon_of_isNormalized A ht))

end Tamalean.Core.AC

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

namespace GTheory

@[simp] theorem free_normTerm (t : Sig.GTerm) : (free Sig).normTerm t = t := rfl

@[simp] theorem free_normFact (f : GFact Sig) : (free Sig).normFact f = f := rfl

@[simp] theorem free_normAction (a : GAction Sig) : (free Sig).normAction a = a := rfl

/-- **The AC engine as a theory carrier.**  Built directly — *not* via `ofNormalizer`,
which hardwires the weak closed-term-only `clashNormalized` and would discard the
gated `acClash`.  Pure AC has no unit law, so the strong
`normFunc_not_fresh` holds.  `constructorStructural` stays at its `false` default: the
carrier-wide free-algebra checks must stay closed for a non-trivial theory, and `argwise`
admits exactly the symbols outside the declared AC ones. -/
def ofACSpec (A : AC.ACSpec Sig.toGTermSignature) : GTheory Sig where
  normTerm := AC.acNorm A
  normFact := GFact.mapTerms (AC.acNorm A)
  normAction := GAction.mapTerms (AC.acNorm A)
  normTerm_idempotent := AC.acNorm_idempotent A
  normFreshOccurs := .of_not_fresh (AC.acNorm_not_fresh A)
  freshSafe := true
  freshSafe_sound := fun _ => AC.acNorm_not_fresh A
  normFunc_congr := fun f as bs h => Normalization.norm_func_congr _ f as bs h
  normFact_eq := fun _ => rfl
  normAction_eq := fun _ => rfl
  argwise := fun f => (A.declFor f).isNone
  argwise_sound := fun f hf args =>
    AC.acNorm_func_id A f args (Or.inl (by simpa using hf))
  clashTerm := AC.acClash A
  clashTerm_sound := AC.acClash_sound A
  freshSubstStable := Normalization.IsNormalizingFor.freshSubstStable
    (AC.acNorm_isNormalizingFor A) A.equations_freshFree
  atomsFixed := ⟨fun n => by simp [AC.acNorm], fun c => by simp [AC.acNorm]⟩
  subtermNormal := AC.acNorm_subtermNormal A
  acCanon := AC.acNorm A
  acCanon_law := ⟨AC.acNorm_head A, AC.acNorm_idempotent A⟩

/-- Outside the declared AC symbols, the AC carrier normalizes argumentwise. -/
theorem ofACSpec_normFunc_argwise (A : AC.ACSpec Sig.toGTermSignature) {f : Sig.FunSym}
    (h : A.declFor f = none) (args : List Sig.GTerm) :
    (ofACSpec A).normTerm (.func f args) = .func f (args.map (ofACSpec A).normTerm) :=
  AC.acNorm_func_id A f args (Or.inl h)

/-- Build a theory from the one user-facing operation: a certified idempotent
term normalizer.  The framework lifts it over facts and actions.  Generic
projection matching stays disabled unless a separately verified theory-aware
matcher is installed.  The open-comparison law, the fixed atoms and the subterm law are not
consequences of normalization alone, so they are asked for (`IsNormalizingFor.freshSubstStable`
gives the first for a faithful normalizer of fresh-free equations). -/
def ofNormalizer (nrm : Sig.GTerm → Sig.GTerm)
    (idempotent : ∀ t, nrm (nrm t) = nrm t)
    (func_not_fresh : ∀ f args, ¬(nrm (.func f args)).IsFresh)
    (func_congr : ∀ f as bs, as.map nrm = bs.map nrm →
      nrm (.func f as) = nrm (.func f bs))
    (fresh_subst : Normalization.FreshSubstStable nrm)
    (atoms_fixed : (∀ n, nrm (.fresh n) = .fresh n) ∧ ∀ c, nrm (.const c) = .const c)
    (subterm_normal : SubtermNormal nrm) :
    GTheory Sig where
  normTerm := nrm
  normFact := GFact.mapTerms nrm
  normAction := GAction.mapTerms nrm
  normTerm_idempotent := idempotent
  normFreshOccurs := .of_not_fresh func_not_fresh
  freshSafe := true
  freshSafe_sound := fun _ => func_not_fresh
  normFunc_congr := func_congr
  normFact_eq := fun _ => rfl
  normAction_eq := fun _ => rfl
  clashTerm := GTermPattern.clashNormalized nrm
  clashTerm_sound := GTermPattern.clashNormalized_sound nrm
  freshSubstStable := fresh_subst
  atomsFixed := atoms_fixed
  subtermNormal := subterm_normal

/-- Like `ofNormalizer`, but only under the **weak** freshness law `NormFreshOccurs`
(unit laws, destructor equations).  The theory is not `freshSafe`, so the closer
disjuncts that rest on the strong law stay disabled. -/
def ofNormalizerWeak (nrm : Sig.GTerm → Sig.GTerm)
    (idempotent : ∀ t, nrm (nrm t) = nrm t)
    (fresh_occurs : NormFreshOccurs nrm)
    (func_congr : ∀ f as bs, as.map nrm = bs.map nrm →
      nrm (.func f as) = nrm (.func f bs))
    (fresh_subst : Normalization.FreshSubstStable nrm)
    (atoms_fixed : (∀ n, nrm (.fresh n) = .fresh n) ∧ ∀ c, nrm (.const c) = .const c)
    (subterm_normal : SubtermNormal nrm) :
    GTheory Sig where
  normTerm := nrm
  normFact := GFact.mapTerms nrm
  normAction := GAction.mapTerms nrm
  normTerm_idempotent := idempotent
  normFreshOccurs := fresh_occurs
  freshSafe := false
  normFunc_congr := func_congr
  normFact_eq := fun _ => rfl
  normAction_eq := fun _ => rfl
  clashTerm := GTermPattern.clashNormalized nrm
  clashTerm_sound := GTermPattern.clashNormalized_sound nrm
  freshSubstStable := fresh_subst
  atomsFixed := atoms_fixed
  subtermNormal := subterm_normal

/-- The former structure field, now a theorem requiring `FreshSafe`. -/
theorem normFunc_not_fresh (T : GTheory Sig) (h : T.FreshSafe) :
    ∀ f args, ¬(T.normTerm (.func f args)).IsFresh := h

theorem freshSafe_of_flag (T : GTheory Sig) (h : T.freshSafe = true) : T.FreshSafe :=
  T.freshSafe_sound h

/-- Equality modulo a theory is represented operationally by equality of normal
forms.  For concrete theories this definition is connected to their equation closure
(see `ofACSpec_termEq_iff` below). -/
def TermEq (T : GTheory Sig) (s t : Sig.GTerm) : Prop :=
  T.normTerm s = T.normTerm t

instance (T : GTheory Sig) (s t : Sig.GTerm) : Decidable (T.TermEq s t) :=
  inferInstanceAs (Decidable (T.normTerm s = T.normTerm t))

/-- A term is normalized exactly when applying the theory normalizer is a no-op. -/
def TermNormalized (T : GTheory Sig) (t : Sig.GTerm) : Prop :=
  T.normTerm t = t

/-- Facts and actions use the analogous fixed-point invariant. -/
def FactNormalized (T : GTheory Sig) (f : GFact Sig) : Prop :=
  T.normFact f = f

def ActionNormalized (T : GTheory Sig) (a : GAction Sig) : Prop :=
  T.normAction a = a

theorem normTerm_normalized (T : GTheory Sig) (t : Sig.GTerm) :
    T.TermNormalized (T.normTerm t) :=
  T.normTerm_idempotent t

theorem normFact_idempotent (T : GTheory Sig) (f : GFact Sig) :
    T.normFact (T.normFact f) = T.normFact f := by
  rw [T.normFact_eq, T.normFact_eq]
  cases f <;>
    simp [GFact.mapTerms, Function.comp_def, T.normTerm_idempotent]

theorem normAction_idempotent (T : GTheory Sig) (a : GAction Sig) :
    T.normAction (T.normAction a) = T.normAction a := by
  rw [T.normAction_eq, T.normAction_eq]
  cases a <;>
    simp [GAction.mapTerms, Function.comp_def, T.normTerm_idempotent]

theorem normFact_normalized (T : GTheory Sig) (f : GFact Sig) :
    T.FactNormalized (T.normFact f) :=
  T.normFact_idempotent f

theorem normAction_normalized (T : GTheory Sig) (a : GAction Sig) :
    T.ActionNormalized (T.normAction a) :=
  T.normAction_idempotent a

/-- The free carrier really represents ordinary syntactic equality. -/
@[simp] theorem free_termEq_iff (s t : Sig.GTerm) :
    (free Sig).TermEq s t ↔ s = t := by
  rfl

/-- The AC carrier represents precisely the equation closure of its spec. -/
theorem ofACSpec_termEq_iff (A : AC.ACSpec Sig.toGTermSignature) (s t : Sig.GTerm) :
    (ofACSpec A).TermEq s t ↔ Normalization.EquationalEq A.equations s t :=
  (AC.acNorm_isNormalizingFor A s t).symm

end GTheory

/-! ## Normalized evaluation -/

theorem GTheory.termEq_of_eq (T : GTheory Sig) {s t : Sig.GTerm} (h : s = t) :
    T.TermEq s t :=
  congrArg T.normTerm h

/-- Replacing a syntactic subpattern by a theory-equal one preserves normalized
evaluation.  The proof is precisely where `normFunc_congr` is consumed. -/
theorem GTermPattern.evalT_replaceP (T : GTheory Sig)
    {src dst : Sig.GTermPattern} {tv : Sig.TermValuation}
    (h : T.TermEq (src.eval tv) (dst.eval tv)) :
    ∀ p : Sig.GTermPattern, (p.replaceP src dst).evalT T tv = p.evalT T tv := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar id =>
      by_cases hp : (GTermPattern.metaVar id : Sig.GTermPattern) = src
      · simp only [GTermPattern.replaceP, hp, ite_true, GTermPattern.evalT]
        simpa [← hp] using h.symm
      · simp [GTermPattern.replaceP, hp]
  | fresh n =>
      by_cases hp : (GTermPattern.fresh n : Sig.GTermPattern) = src
      · simp only [GTermPattern.replaceP, hp, ite_true, GTermPattern.evalT]
        simpa [← hp] using h.symm
      · simp [GTermPattern.replaceP, hp]
  | const c =>
      by_cases hp : (GTermPattern.const c : Sig.GTermPattern) = src
      · simp only [GTermPattern.replaceP, hp, ite_true, GTermPattern.evalT]
        simpa [← hp] using h.symm
      · simp [GTermPattern.replaceP, hp]
  | func f args ih =>
      by_cases hp : (GTermPattern.func f args : Sig.GTermPattern) = src
      · simp only [GTermPattern.replaceP, hp, ite_true, GTermPattern.evalT]
        simpa [← hp] using h.symm
      · simp only [GTermPattern.replaceP, hp, ite_false, GTermPattern.evalT,
          GTermPattern.eval_func, GTermPattern.replacePList_eq, List.map_map]
        apply T.normFunc_congr
        simpa [Function.comp_def, GTermPattern.evalT] using List.map_congr_left ih

/-- Action-level lifting of `GTermPattern.evalT_replaceP`. -/
theorem GActionPattern.evalT_replaceP (T : GTheory Sig)
    {src dst : Sig.GTermPattern} {tv : Sig.TermValuation}
    (h : T.TermEq (src.eval tv) (dst.eval tv)) (A : GActionPattern Sig) :
    (A.replaceP src dst).evalT T tv = A.evalT T tv := by
  unfold GActionPattern.evalT
  rw [T.normAction_eq, T.normAction_eq]
  cases A with
  | Fresh p | K p | KU p =>
      simp only [GActionPattern.replaceP, GActionPattern.eval, GAction.mapTerms]
      congr 1
      exact GTermPattern.evalT_replaceP T h p
  | ProtoAction a args =>
      simp only [GActionPattern.replaceP, GActionPattern.eval, GAction.mapTerms,
        List.map_map]
      congr 1
      simpa [Function.comp_def, GTermPattern.evalT] using
        List.map_congr_left (l := args) (fun p _ => GTermPattern.evalT_replaceP T h p)

/-- Fact-level lifting of `GTermPattern.evalT_replaceP`. -/
theorem GFactPattern.evalT_replaceP (T : GTheory Sig)
    {src dst : Sig.GTermPattern} {tv : Sig.TermValuation}
    (h : T.TermEq (src.eval tv) (dst.eval tv)) (F : GFactPattern Sig) :
    (F.replaceP src dst).evalT T tv = F.evalT T tv := by
  unfold GFactPattern.evalT
  rw [T.normFact_eq, T.normFact_eq]
  cases F with
  | In p | Out p | Fr p | KD p | KU p =>
      simp only [GFactPattern.replaceP, GFactPattern.eval, GFact.mapTerms]
      congr 1
      exact GTermPattern.evalT_replaceP T h p
  | ProtoFact f args =>
      simp only [GFactPattern.replaceP, GFactPattern.eval, GFact.mapTerms,
        List.map_map]
      congr 1
      simpa [Function.comp_def, GTermPattern.evalT] using
        List.map_congr_left (l := args) (fun p _ => GTermPattern.evalT_replaceP T h p)

theorem GTheory.clashTermList_sound (T : GTheory Sig) :
    ∀ {ps qs : List Sig.GTermPattern}, T.clashTermList ps qs = true →
      ∀ tv tv', ps.map (fun p => T.normTerm (p.eval tv)) ≠
        qs.map (fun q => T.normTerm (q.eval tv'))
  | p :: ps, q :: qs, h, tv, tv' => by
      simp only [clashTermList, Bool.or_eq_true] at h
      simp only [List.map_cons]
      rcases h with hpq | htail
      · exact fun he => T.clashTerm_sound hpq tv tv' (by injection he)
      · exact fun he => T.clashTermList_sound htail tv tv' (by injection he)
  | [], _, h, _, _ => by simp [clashTermList] at h
  | _ :: _, [], h, _, _ => by simp [clashTermList] at h

theorem GTheory.clashFact_sound (T : GTheory Sig) {F G : GFactPattern Sig}
    (h : T.clashFact F G = true) : ∀ tv tv', F.evalT T tv ≠ G.evalT T tv' := by
  intro tv tv' he
  unfold GFactPattern.evalT at he
  rw [T.normFact_eq, T.normFact_eq] at he
  cases F <;> cases G <;> simp only [GFactPattern.eval, GFact.mapTerms] at he <;>
    first
      | exact GFact.noConfusion rfl (heq_of_eq he)
      | (injection he with he'; exact T.clashTerm_sound (by simpa [clashFact] using h) tv tv' he')
      | (simp only [clashFact, Bool.or_eq_true, decide_eq_true_eq] at h
         injection he with hsym hargs
         rcases h with (hs | hlen) | hcl
         · exact hs hsym
         · exact hlen (by simpa using congrArg List.length hargs)
         · exact T.clashTermList_sound hcl tv tv' (by
             simpa [List.map_map, Function.comp_def] using hargs))

theorem GTheory.clashAction_sound (T : GTheory Sig) {A B : GActionPattern Sig}
    (h : T.clashAction A B = true) : ∀ tv tv', A.evalT T tv ≠ B.evalT T tv' := by
  intro tv tv' he
  unfold GActionPattern.evalT at he
  rw [T.normAction_eq, T.normAction_eq] at he
  cases A <;> cases B <;> simp only [GActionPattern.eval, GAction.mapTerms] at he <;>
    first
      | exact GAction.noConfusion rfl (heq_of_eq he)
      | (injection he with he'; exact T.clashTerm_sound (by simpa [clashAction] using h) tv tv' he')
      | (simp only [clashAction, Bool.or_eq_true, decide_eq_true_eq] at h
         injection he with hsym hargs
         rcases h with (hs | hlen) | hcl
         · exact hs hsym
         · exact hlen (by simpa using congrArg List.length hargs)
         · exact T.clashTermList_sound hcl tv tv' (by
             simpa [List.map_map, Function.comp_def] using hargs))

/-- **The payoff of putting the normalizer at fact level**: under the free theory,
normalized evaluation *is* evaluation — by `rfl`, so nothing downstream changes shape
and no protocol without a theory pays anything. -/
@[simp] theorem GFactPattern.evalT_free (F : GFactPattern Sig) (tv : Sig.TermValuation) :
    F.evalT (GTheory.free Sig) tv = F.eval tv := rfl

@[simp] theorem GActionPattern.evalT_free (A : GActionPattern Sig)
    (tv : Sig.TermValuation) : A.evalT (GTheory.free Sig) tv = A.eval tv := rfl

theorem GFactPattern.evalT_congr (T : GTheory Sig) (F : GFactPattern Sig)
    {tv₁ tv₂ : Sig.TermValuation} (h : ∀ id ∈ F.metas, tv₁ id = tv₂ id) :
    F.evalT T tv₁ = F.evalT T tv₂ := by
  unfold GFactPattern.evalT
  rw [GFactPattern.eval_congr F h]

theorem GActionPattern.evalT_congr (T : GTheory Sig) (A : GActionPattern Sig)
    {tv₁ tv₂ : Sig.TermValuation} (h : ∀ id ∈ A.metas, tv₁ id = tv₂ id) :
    A.evalT T tv₁ = A.evalT T tv₂ := by
  unfold GActionPattern.evalT
  rw [GActionPattern.eval_congr A h]

end Tamalean.Core
