import TamaleanCore.ClashDH

/-!
# A protocol's equational theory, as the semantics will consume it

The carrier for the modulo-E work, built so that **a protocol declaring no theory pays
nothing** — in reduction time and in proof obligations alike.

The fact and action normalizers are *fields with `fun x => x` defaults*, not values
derived from `normTerm` by mapping over arguments.  That is the whole design decision.
Deriving them would make them non-definitional at the identity, because
`List.map id args = args` is a theorem and not `rfl`, and a rewrite obligation would
then sit in front of every generic lemma about steps even for the free theory.  As
fields they *are* definitionally the identity — `GFactPattern.evalT_free` is `rfl` —
while `normFact_eq` / `normAction_eq` keep them honest against `normTerm`.

(Concrete goals were never at risk either way: `List.map id` on a literal list computes,
so `decide`/`rfl` facts about concrete traces are unaffected.  It is the generic lemmas
that this protects.)

`GTheory.free` is the default.  `GTheory.dh` installs the certified `dhNorm`
(`DHNormalizeSpec.dhNorm_isNormalizingFor`) for the equation
`exp(exp(b,x),y) = exp(exp(b,y),x)`.  This is the exponent-tower commutativity fragment
needed by the current DH example, not the full Tamarin DH algebra with exponent
multiplication, inverse, and unit laws; other function symbols remain opaque.

The second half lifts the routing criterion of `DeterminateMatch.lean` from terms to
facts and actions, which is the form a source refinement would use: steer the search to
positions passing `DeterminateFact`, and there inversion pins the valuation exactly as
it does today (`evalT_determinesFact`).

The operational semantics wires this carrier into `GStep.premise` / `.label` /
`.conclusion`; valid transitions require the step and registry to use the same theory.
Consequently every observable fact and action in a valid trace, and every fact in its
reachable states, is normalized.  (`GStep.valuation` is retained as the rule-instance
witness; it is not an observable state or label payload.)  Boundary APIs normalize
queries before membership, and formula/constraint equality compares normal forms, so
reasoning modulo the theory reduces to ordinary syntactic reasoning over canonical
terms.

The exception is valuation recovery by legacy syntactic pattern matching.  That
free-algebra argument is unsound for non-trivial theories, so `syntacticMatching`
explicitly gates it; theory-aware reductions use normalized evaluation, normalized
argument equations, and `clashTerm` instead.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-! ## Applying a term normalizer to a fact or an action -/

def GFact.mapTerms (nrm : Sig.GTerm → Sig.GTerm) : GFact Sig → GFact Sig
  | .In t => .In (nrm t)
  | .Out t => .Out (nrm t)
  | .Fr t => .Fr (nrm t)
  | .KD t => .KD (nrm t)
  | .KU t => .KU (nrm t)
  | .ProtoFact s args => .ProtoFact s (args.map nrm)

def GAction.mapTerms (nrm : Sig.GTerm → Sig.GTerm) : GAction Sig → GAction Sig
  | .Fresh t => .Fresh (nrm t)
  | .K t => .K (nrm t)
  | .KU t => .KU (nrm t)
  | .ProtoAction a args => .ProtoAction a (args.map nrm)

/-! A universally sound fallback clash test.  Without any algebra-specific
shape laws, only two closed terms can safely be separated by normalization;
open structured patterns conservatively return `false`. -/

def GTermPattern.clashNormalized (nrm : GTerm TSig → GTerm TSig) :
    GTermPattern TSig → GTermPattern TSig → Bool
  | .concrete s, .concrete t => decide (nrm s ≠ nrm t)
  | _, _ => false

theorem GTermPattern.clashNormalized_sound (nrm : GTerm TSig → GTerm TSig)
    {p q : GTermPattern TSig} (h : p.clashNormalized nrm q = true) :
    ∀ tv tv', nrm (p.eval tv) ≠ nrm (q.eval tv') := by
  cases p <;> cases q <;> simp [clashNormalized] at h ⊢
  exact fun _ _ => h

/-! ## The theory carrier -/

/-- A protocol's equational theory, as the semantics will consume it.

The fact and action normalizers are **fields, not derived**, on purpose.  Deriving them
from `normTerm` by `mapTerms` would make them non-definitional at the identity
(`List.map id args = args` is a theorem, not `rfl`), which would put a rewrite in front
of every generic lemma about steps even for protocols that declare no theory.  As
fields with `fun x => x` defaults they *are* definitionally the identity; the coherence
obligations keep them honest. -/
structure GTheory (Sig : GProtocolSignature) where
  normTerm : Sig.GTerm → Sig.GTerm := fun t => t
  normFact : GFact Sig → GFact Sig := fun f => f
  normAction : GAction Sig → GAction Sig := fun a => a
  /-- Normalization is a projection onto normal forms. -/
  normTerm_idempotent : ∀ t, normTerm (normTerm t) = normTerm t := by
    intro t; rfl
  /-- Equational normalization cannot turn a constructor application into a
  fresh name.  The generic attacker uses this to rule out constructor rules as
  sources of freshly generated atoms. -/
  normFunc_not_fresh : ∀ f args, ¬(normTerm (.func f args)).IsFresh
  /-- Equality of normalized arguments is a congruence for function
  application.  This is the exact law needed to rewrite a subterm modulo the
  equational theory while keeping the surrounding term well-defined. -/
  normFunc_congr : ∀ f as bs, as.map normTerm = bs.map normTerm →
    normTerm (.func f as) = normTerm (.func f bs)
  normFact_eq : ∀ f, normFact f = f.mapTerms normTerm := by
    intro f; cases f <;> simp [GFact.mapTerms]
  normAction_eq : ∀ a, normAction a = a.mapTerms normTerm := by
    intro a; cases a <;> simp [GAction.mapTerms]
  /-- Legacy projection matching is sound only when normalization is the
  identity.  General theories default to `false`; theory-aware reductions may
  still operate independently. -/
  syntacticMatching : Bool := false
  syntacticMatching_sound : syntacticMatching = true → ∀ t, normTerm t = t := by
    intro h
    simp at h
  /-- Algebra-aware term non-coincidence.  A user-supplied normalizer gets the
  closed-term fallback automatically; theories can install a stronger verified
  test (as DH does). -/
  clashTerm : Sig.GTermPattern → Sig.GTermPattern → Bool :=
    GTermPattern.clashNormalized normTerm
  clashTerm_sound : ∀ {p q}, clashTerm p q = true → ∀ tv tv',
      normTerm (p.eval tv) ≠ normTerm (q.eval tv')

namespace GTheory

/-- **The free theory**: no equations, every normalizer definitionally the identity. -/
def free (Sig : GProtocolSignature) : GTheory Sig where
  normFunc_not_fresh := by simp [GTerm.IsFresh]
  normFunc_congr := by simp_all
  syntacticMatching := true
  syntacticMatching_sound := by simp
  clashTerm := GTermPattern.clash
  clashTerm_sound := by
    intro p q h tv tv'
    exact GTermPattern.clash_sound h tv tv'

@[simp] theorem free_normTerm (t : Sig.GTerm) : (free Sig).normTerm t = t := rfl
@[simp] theorem free_normFact (f : GFact Sig) : (free Sig).normFact f = f := rfl
@[simp] theorem free_normAction (a : GAction Sig) : (free Sig).normAction a = a := rfl

/-- **The DH theory**: exponent commutativity, normalized by `dhNorm`. -/
def dh (Sig : GProtocolSignature) (exp : Sig.FunSym) : GTheory Sig where
  normTerm := DH.dhNorm exp
  normFact := GFact.mapTerms (DH.dhNorm exp)
  normAction := GAction.mapTerms (DH.dhNorm exp)
  normTerm_idempotent := DH.dhNorm_idempotent exp
  normFunc_not_fresh := by
    intro f args hfresh
    have hshape := DH.topShape_dhNorm exp (GTerm.func f args)
    cases hnorm : DH.dhNorm exp (GTerm.func f args) with
    | fresh n => simp [DH.topShape, hnorm] at hshape
    | const s => simp [GTerm.IsFresh, hnorm] at hfresh
    | func g ts => simp [GTerm.IsFresh, hnorm] at hfresh
  normFunc_congr := by
    intro f as bs h
    simp only [DH.dhNorm]
    rw [DH.Fix.dhNormList_eq, DH.Fix.dhNormList_eq, h]
  normFact_eq := fun _ => rfl
  normAction_eq := fun _ => rfl
  clashTerm := DH.clashDH exp
  clashTerm_sound := DH.clashDH_sound exp

/-- Build a theory from the one user-facing operation: a certified idempotent
term normalizer.  The framework lifts it over facts and actions.  Generic
projection matching stays disabled unless a separately verified theory-aware
matcher is installed. -/
def ofNormalizer (nrm : Sig.GTerm → Sig.GTerm)
    (idempotent : ∀ t, nrm (nrm t) = nrm t)
    (func_not_fresh : ∀ f args, ¬(nrm (.func f args)).IsFresh)
    (func_congr : ∀ f as bs, as.map nrm = bs.map nrm →
      nrm (.func f as) = nrm (.func f bs)) : GTheory Sig where
  normTerm := nrm
  normFact := GFact.mapTerms nrm
  normAction := GAction.mapTerms nrm
  normTerm_idempotent := idempotent
  normFunc_not_fresh := func_not_fresh
  normFunc_congr := func_congr
  normFact_eq := fun _ => rfl
  normAction_eq := fun _ => rfl
  clashTerm := GTermPattern.clashNormalized nrm
  clashTerm_sound := GTermPattern.clashNormalized_sound nrm

/-- Equality modulo a theory is represented operationally by equality of normal
forms.  For concrete theories this definition is connected to their equation closure
(see `dh_termEq_iff` below). -/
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

theorem normFact_eq_self_of_syntacticMatching (T : GTheory Sig)
    (h : T.syntacticMatching = true) (f : GFact Sig) : T.normFact f = f := by
  have hn : T.normTerm = id := funext (T.syntacticMatching_sound h)
  rw [T.normFact_eq]
  cases f <;> simp [GFact.mapTerms, hn]

theorem normAction_eq_self_of_syntacticMatching (T : GTheory Sig)
    (h : T.syntacticMatching = true) (a : GAction Sig) : T.normAction a = a := by
  have hn : T.normTerm = id := funext (T.syntacticMatching_sound h)
  rw [T.normAction_eq]
  cases a <;> simp [GAction.mapTerms, hn]

theorem normTerm_eq_self_of_syntacticMatching (T : GTheory Sig)
    (h : T.syntacticMatching = true) (t : Sig.GTerm) : T.normTerm t = t :=
  T.syntacticMatching_sound h t

/-- The free carrier really represents ordinary syntactic equality. -/
@[simp] theorem free_termEq_iff (s t : Sig.GTerm) :
    (free Sig).TermEq s t ↔ s = t := by
  rfl

/-- The DH carrier represents precisely the certified exponent-commutativity
closure from `DHNormalizeSpec`. -/
theorem dh_termEq_iff (exp : Sig.FunSym) (s t : Sig.GTerm) :
    (dh Sig exp).TermEq s t ↔
      Normalization.EquationalEq (DH.dhEq exp) s t := by
  exact (DH.dhNorm_isNormalizingFor exp s t).symm

end GTheory

/-! ## Normalized evaluation -/

def GFactPattern.evalT (T : GTheory Sig) (F : GFactPattern Sig) (tv : Sig.TermValuation) :
    GFact Sig := T.normFact (F.eval tv)

def GActionPattern.evalT (T : GTheory Sig) (A : GActionPattern Sig)
    (tv : Sig.TermValuation) : GAction Sig := T.normAction (A.eval tv)

def GTermPattern.evalT (T : GTheory Sig) (p : Sig.GTermPattern)
    (tv : Sig.TermValuation) : Sig.GTerm := T.normTerm (p.eval tv)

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
      · simp only [GTermPattern.replaceP, hp, if_true, GTermPattern.evalT]
        simpa [← hp] using h.symm
      · simp [GTermPattern.replaceP, hp]
  | concrete t =>
      by_cases hp : (GTermPattern.concrete t : Sig.GTermPattern) = src
      · simp only [GTermPattern.replaceP, hp, if_true, GTermPattern.evalT]
        simpa [← hp] using h.symm
      · simp [GTermPattern.replaceP, hp]
  | func f args ih =>
      by_cases hp : (GTermPattern.func f args : Sig.GTermPattern) = src
      · simp only [GTermPattern.replaceP, hp, if_true, GTermPattern.evalT]
        simpa [← hp] using h.symm
      · simp only [GTermPattern.replaceP, hp, if_false, GTermPattern.evalT,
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

theorem GTermPattern.evalT_eq_eval_of_syntacticMatching (T : GTheory Sig)
    (h : T.syntacticMatching = true) (p : Sig.GTermPattern)
    (tv : Sig.TermValuation) : p.evalT T tv = p.eval tv :=
  T.normTerm_eq_self_of_syntacticMatching h _

theorem GFactPattern.evalT_eq_eval_of_syntacticMatching (T : GTheory Sig)
    (h : T.syntacticMatching = true) (F : GFactPattern Sig)
    (tv : Sig.TermValuation) : F.evalT T tv = F.eval tv :=
  T.normFact_eq_self_of_syntacticMatching h _

theorem GActionPattern.evalT_eq_eval_of_syntacticMatching (T : GTheory Sig)
    (h : T.syntacticMatching = true) (A : GActionPattern Sig)
    (tv : Sig.TermValuation) : A.evalT T tv = A.eval tv :=
  T.normAction_eq_self_of_syntacticMatching h _

def GTheory.clashTermList (T : GTheory Sig) :
    List Sig.GTermPattern → List Sig.GTermPattern → Bool
  | p :: ps, q :: qs => T.clashTerm p q || T.clashTermList ps qs
  | _, _ => false

def GTheory.clashFact (T : GTheory Sig) :
    GFactPattern Sig → GFactPattern Sig → Bool
  | .In a, .In b | .Out a, .Out b | .Fr a, .Fr b
  | .KD a, .KD b | .KU a, .KU b => T.clashTerm a b
  | .ProtoFact s as, .ProtoFact t bs =>
      decide (s ≠ t) || decide (as.length ≠ bs.length) || T.clashTermList as bs
  | _, _ => true

def GTheory.clashAction (T : GTheory Sig) :
    GActionPattern Sig → GActionPattern Sig → Bool
  | .Fresh a, .Fresh b | .K a, .K b | .KU a, .KU b => T.clashTerm a b
  | .ProtoAction s as, .ProtoAction t bs =>
      decide (s ≠ t) || decide (as.length ≠ bs.length) || T.clashTermList as bs
  | _, _ => true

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
      | exact GFact.noConfusion he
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
      | exact GAction.noConfusion he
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


/-! ## The routing criterion, lifted to facts and actions

This is the form the checker would consume: a source refinement steers the search to
fact positions that pass `DeterminateFact`, and there inversion still pins the
valuation exactly as it does today. -/

namespace DH

/-- `Determinate`, at a fact pattern. -/
def DeterminateFact (exp : Sig.FunSym) : GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => Determinate exp t
  | .ProtoFact _ args => DeterminateList exp args

/-- `Determinate`, at an action pattern. -/
def DeterminateAction (exp : Sig.FunSym) : GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => Determinate exp t
  | .ProtoAction _ args => DeterminateList exp args

private theorem det_of_list {exp : Sig.FunSym} {args : List Sig.GTermPattern}
    {v₁ v₂ : Sig.TermValuation}
    (h₁ : ∀ id, dhNorm exp (v₁ id) = v₁ id) (h₂ : ∀ id, dhNorm exp (v₂ id) = v₂ id)
    (hdet : DeterminateList exp args = true)
    (heq : (args.map (GTermPattern.eval · v₁)).map (dhNorm exp)
      = (args.map (GTermPattern.eval · v₂)).map (dhNorm exp)) :
    ∀ id ∈ args.flatMap GTermPattern.metas, v₁ id = v₂ id := by
  intro id hid
  simp only [List.mem_flatMap] at hid
  obtain ⟨q, hq, hqid⟩ := hid
  refine evalN_determines exp h₁ h₂ q (determinateList_mem exp hdet q hq) ?_ id hqid
  simp only [List.map_map] at heq
  exact map_eq_pointwise args heq q hq

/-- **Fact-level determinacy modulo DH.**  At a fact position the criterion accepts,
two runs explaining the same (normalized) fact agree on its metavariables — which is
exactly what a backward search needs in order to invert there. -/
theorem evalT_determinesFact (exp : Sig.FunSym) {v₁ v₂ : Sig.TermValuation}
    (h₁ : ∀ id, dhNorm exp (v₁ id) = v₁ id) (h₂ : ∀ id, dhNorm exp (v₂ id) = v₂ id)
    (F : GFactPattern Sig) (hdet : DeterminateFact exp F = true)
    (heq : F.evalT (GTheory.dh Sig exp) v₁ = F.evalT (GTheory.dh Sig exp) v₂) :
    ∀ id ∈ F.metas, v₁ id = v₂ id := by
  cases F with
  | In t | Out t | Fr t | KD t | KU t =>
      simp only [GFactPattern.evalT, GTheory.dh, GFact.mapTerms, GFactPattern.eval] at heq
      injection heq with heq
      exact evalN_determines exp h₁ h₂ t hdet heq
  | ProtoFact s args =>
      simp only [GFactPattern.evalT, GTheory.dh, GFact.mapTerms, GFactPattern.eval] at heq
      injection heq with _ heq
      exact det_of_list h₁ h₂ hdet heq

end DH

end TamaleanCore
