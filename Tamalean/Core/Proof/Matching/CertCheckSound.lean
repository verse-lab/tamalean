import Tamalean.Engine.Proof.Matching.CertCheck
import Tamalean.Core.Proof.Matching.ValuationsBridge
import Tamalean.Core.Theory.ClashSound
import Tamalean.Core.Normalized.Origination
import Tamalean.Core.Proof.Matching.UnifySound

/-!
# The carrier gate: the proofs

The laws the gates of syntactic matching rest on, and that no gate is narrower than the flag it
replaced.  The code they are about is in `CertCheck.lean`.
-/

namespace Tamalean.Core

variable {Sig : GProtocolSignature}

/-! #### The pattern-local class

`GTerm.argwiseAlongCert`/`GTermPattern.argwiseAlongCert` are `DerivedSources.argwiseAlong`
verbatim (`GTerm.argwiseAlongCert_eq` in `RefutationChecker`): every function symbol occurring in the
term satisfies `argwise`; metavariables and atoms pass.  `concreteNormal` adds the atom side,
decided on the carrier. -/

namespace GTerm

variable {TSig : GTermSignature}

@[simp] theorem argwiseAlongListCert_eq (argwise : TSig.FunSym → Bool) (ts : List (GTerm TSig)) :
    argwiseAlongListCert argwise ts = ts.all (argwiseAlongCert argwise) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [argwiseAlongListCert, ih]

@[simp] theorem argwiseAlongCert_fresh (argwise : TSig.FunSym → Bool) (n : Nat) :
    (fresh (TSig := TSig) n).argwiseAlongCert argwise = true := rfl

@[simp] theorem argwiseAlongCert_const (argwise : TSig.FunSym → Bool) (s : String) :
    (const (TSig := TSig) s).argwiseAlongCert argwise = true := rfl

@[simp] theorem argwiseAlongCert_func (argwise : TSig.FunSym → Bool) (f : TSig.FunSym)
    (args : List (GTerm TSig)) :
    (func f args).argwiseAlongCert argwise = (argwise f && args.all (argwiseAlongCert argwise)) := by
  rw [show (func f args).argwiseAlongCert argwise
        = (argwise f && argwiseAlongListCert argwise args) from rfl,
      argwiseAlongListCert_eq]

end GTerm

namespace GTermPattern

variable {TSig : GTermSignature}

@[simp] theorem argwiseAlongListCert_eq (argwise : TSig.FunSym → Bool)
    (ps : List (GTermPattern TSig)) :
    argwiseAlongListCert argwise ps = ps.all (argwiseAlongCert argwise) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [argwiseAlongListCert, ih]

@[simp] theorem argwiseAlongCert_metaVar (argwise : TSig.FunSym → Bool) (id : TermMetaId) :
    (metaVar (TSig := TSig) id).argwiseAlongCert argwise = true := rfl

@[simp] theorem argwiseAlongCert_fresh (argwise : TSig.FunSym → Bool) (n : Nat) :
    (fresh (TSig := TSig) n).argwiseAlongCert argwise = true := rfl

@[simp] theorem argwiseAlongCert_const (argwise : TSig.FunSym → Bool) (c : String) :
    (const (TSig := TSig) c).argwiseAlongCert argwise = true := rfl

@[simp] theorem argwiseAlongCert_func (argwise : TSig.FunSym → Bool) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (func f args).argwiseAlongCert argwise
      = (argwise f && args.all (argwiseAlongCert argwise)) := by
  rw [show (func f args).argwiseAlongCert argwise
        = (argwise f && argwiseAlongListCert argwise args) from rfl,
      argwiseAlongListCert_eq]

@[simp] theorem concreteNormalList_eq (nrm : GTerm TSig → GTerm TSig)
    (ps : List (GTermPattern TSig)) :
    concreteNormalList nrm ps = ps.all (concreteNormal nrm) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [concreteNormalList, ih]

@[simp] theorem concreteNormal_metaVar (nrm : GTerm TSig → GTerm TSig) (id : TermMetaId) :
    (metaVar (TSig := TSig) id).concreteNormal nrm = true := rfl

@[simp] theorem concreteNormal_fresh (nrm : GTerm TSig → GTerm TSig) (n : Nat) :
    (fresh n).concreteNormal nrm = decide (nrm (.fresh n) = .fresh n) := rfl

@[simp] theorem concreteNormal_const (nrm : GTerm TSig → GTerm TSig) (c : String) :
    (const c).concreteNormal nrm = decide (nrm (.const c) = .const c) := rfl

@[simp] theorem concreteNormal_func (nrm : GTerm TSig → GTerm TSig) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (func f args).concreteNormal nrm = args.all (concreteNormal nrm) := by
  rw [show (func f args).concreteNormal nrm = concreteNormalList nrm args from rfl,
      concreteNormalList_eq]

@[simp] theorem argwiseNormal_metaVar (nrm : GTerm TSig → GTerm TSig)
    (argwise : TSig.FunSym → Bool) (id : TermMetaId) :
    (metaVar (TSig := TSig) id).argwiseNormal nrm argwise = true := rfl

end GTermPattern

/-! #### What the pattern-local class buys

The carrier-side obligation, its trivial and per-theory instances, and the one law the
soundness proofs consume: on the class, normalizing an instance is instantiating at the
normalized valuation.  Stated here, upstream of `DerivedSources`; `RefutationChecker`
packages it as a `DerivedSources.PatternLaw`. -/

/-- Normalization is argument-wise at every symbol `argwise` admits — the `argwise` field
of `DerivedSources.ArgwiseAt` on its own.  The atom laws are not needed: the class decides
them per pattern (`GTermPattern.concreteNormal`). -/
def GTheory.ArgwiseFuncs (T : GTheory Sig) (argwise : Sig.FunSym → Bool) : Prop :=
  ∀ f : Sig.FunSym, argwise f = true → ∀ args : List Sig.GTerm,
    T.normTerm (.func f args) = .func f (args.map T.normTerm)

/-- Admitting no symbol asks nothing of the carrier — the default gate is sound everywhere. -/
theorem GTheory.argwiseFuncs_none (T : GTheory Sig) : T.ArgwiseFuncs (fun _ => false) :=
  fun _ h => by simp at h

/-- **The carrier's own gate.**  Every theory carries the symbols at which its normalizer
is argument-wise, together with the proof; `argwise` is what the pattern-local reduction
gates should default to, rather than the vacuous `fun _ => false`. -/
theorem GTheory.argwiseFuncs_self (T : GTheory Sig) : T.ArgwiseFuncs T.argwise :=
  T.argwise_sound

@[simp] theorem GTheory.free_argwise (f : Sig.FunSym) : (GTheory.free Sig).argwise f = true :=
  rfl

/-- The AC carrier is argument-wise outside its declared symbols. -/
theorem GTheory.ofACSpec_argwiseFuncs (A : AC.ACSpec Sig.toGTermSignature) :
    (GTheory.ofACSpec A).ArgwiseFuncs (fun f => (A.declFor f).isNone) :=
  fun f hf args => GTheory.ofACSpec_normFunc_argwise A (by simpa using hf) args

/-- **The law.**  Normalizing an instance of a class pattern is instantiating at the
normalized valuation — pattern-local: nothing is assumed about symbols the pattern does
not mention, and its names are normal forms by the decided check. -/
theorem GTermPattern.normTerm_eval_of_argwiseNormal (T : GTheory Sig)
    {argwise : Sig.FunSym → Bool} (hfun : T.ArgwiseFuncs argwise) (ρ : Sig.TermValuation) :
    ∀ p : Sig.GTermPattern, p.argwiseNormal T.normTerm argwise = true →
      T.normTerm (p.eval ρ) = p.eval (fun m => T.normTerm (ρ m)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; rfl
  | fresh n =>
      intro ht
      simp only [GTermPattern.argwiseNormal, GTermPattern.concreteNormal_fresh,
        Bool.and_eq_true, decide_eq_true_eq] at ht
      exact ht.2
  | const c =>
      intro ht
      simp only [GTermPattern.argwiseNormal, GTermPattern.concreteNormal_const,
        Bool.and_eq_true, decide_eq_true_eq] at ht
      exact ht.2
  | func f args ih =>
      intro hp
      simp only [GTermPattern.argwiseNormal, GTermPattern.argwiseAlongCert_func,
        GTermPattern.concreteNormal_func, Bool.and_eq_true, List.all_eq_true] at hp
      obtain ⟨⟨hf, hargs⟩, hnorm⟩ := hp
      simp only [GTermPattern.eval_func]
      rw [hfun f hf]
      congr 1
      simp only [List.map_map]
      refine List.map_congr_left fun a ha => ih a ha ?_
      rw [GTermPattern.argwiseNormal, Bool.and_eq_true]
      exact ⟨hargs a ha, hnorm a ha⟩

/-- The law at fact level. -/
theorem GFactPattern.evalT_eq_eval_normTv_of_argwiseNormal (T : GTheory Sig)
    {argwise : Sig.FunSym → Bool} (hfun : T.ArgwiseFuncs argwise) (F : GFactPattern Sig)
    (hF : F.argwiseNormal T.normTerm argwise = true) (ρ : Sig.TermValuation) :
    F.evalT T ρ = F.eval (fun m => T.normTerm (ρ m)) := by
  rw [GFactPattern.evalT, T.normFact_eq]
  cases F with
  | In p | Out p | Fr p | KD p | KU p =>
      exact congrArg _ (GTermPattern.normTerm_eval_of_argwiseNormal T hfun ρ p hF)
  | ProtoFact s args =>
      simp only [GFactPattern.eval, GFact.mapTerms, List.map_map]
      refine congrArg _ (List.map_congr_left fun p hp =>
        GTermPattern.normTerm_eval_of_argwiseNormal T hfun ρ p ?_)
      simp only [GFactPattern.argwiseNormal, List.all_eq_true] at hF
      exact hF p hp

/-- The law at action level. -/
theorem GActionPattern.evalT_eq_eval_normTv_of_argwiseNormal (T : GTheory Sig)
    {argwise : Sig.FunSym → Bool} (hfun : T.ArgwiseFuncs argwise) (A : GActionPattern Sig)
    (hA : A.argwiseNormal T.normTerm argwise = true) (ρ : Sig.TermValuation) :
    A.evalT T ρ = A.eval (fun m => T.normTerm (ρ m)) := by
  rw [GActionPattern.evalT, T.normAction_eq]
  cases A with
  | Fresh p | K p | KU p =>
      exact congrArg _ (GTermPattern.normTerm_eval_of_argwiseNormal T hfun ρ p hA)
  | ProtoAction a args =>
      simp only [GActionPattern.eval, GAction.mapTerms, List.map_map]
      refine congrArg _ (List.map_congr_left fun p hp =>
        GTermPattern.normTerm_eval_of_argwiseNormal T hfun ρ p ?_)
      simp only [GActionPattern.argwiseNormal, List.all_eq_true] at hA
      exact hA p hp

/-- At an already normalized valuation the law reads: normalized evaluation **is**
evaluation — the shape every gate consequence takes. -/
theorem GFactPattern.evalT_eq_eval_norm_of_argwiseNormal (T : GTheory Sig)
    {argwise : Sig.FunSym → Bool} (hfun : T.ArgwiseFuncs argwise) (F : GFactPattern Sig)
    (hF : F.argwiseNormal T.normTerm argwise = true) (tv : Sig.TermValuation) :
    F.evalT T (fun m => T.normTerm (tv m)) = F.eval (fun m => T.normTerm (tv m)) := by
  rw [GFactPattern.evalT_eq_eval_normTv_of_argwiseNormal T hfun F hF]
  congr 1
  funext m
  exact T.normTerm_idempotent _

theorem GActionPattern.evalT_eq_eval_norm_of_argwiseNormal (T : GTheory Sig)
    {argwise : Sig.FunSym → Bool} (hfun : T.ArgwiseFuncs argwise) (A : GActionPattern Sig)
    (hA : A.argwiseNormal T.normTerm argwise = true) (tv : Sig.TermValuation) :
    A.evalT T (fun m => T.normTerm (tv m)) = A.eval (fun m => T.normTerm (tv m)) := by
  rw [GActionPattern.evalT_eq_eval_normTv_of_argwiseNormal T hfun A hA]
  congr 1
  funext m
  exact T.normTerm_idempotent _

/-- Two action patterns whose instances coincide modulo a term-wise normalizer have the
same head — so the emitter of an observed query instance is among the registry actions
the gate inspects. -/
theorem GActionPattern.sameHead_of_evalT_eq (T : GTheory Sig) {A B : GActionPattern Sig}
    {v v' : Sig.TermValuation} (h : A.evalT T v = B.evalT T v') : A.sameHead B = true := by
  unfold GActionPattern.evalT at h
  rw [T.normAction_eq, T.normAction_eq] at h
  cases A <;> cases B <;> simp only [GActionPattern.eval, GAction.mapTerms] at h <;>
    first
      | exact GAction.noConfusion rfl (heq_of_eq h)
      | rfl
      | (injection h with hs _
         simp [GActionPattern.sameHead, hs])

/-- The same when the query side is read plainly. -/
theorem GActionPattern.sameHead_of_evalT_eq_eval (T : GTheory Sig) {A B : GActionPattern Sig}
    {v v' : Sig.TermValuation} (h : A.evalT T v = B.eval v') : A.sameHead B = true := by
  unfold GActionPattern.evalT at h
  rw [T.normAction_eq] at h
  cases A <;> cases B <;> simp only [GActionPattern.eval, GAction.mapTerms] at h <;>
    first
      | exact GAction.noConfusion rfl (heq_of_eq h)
      | rfl
      | (injection h with hs _
         simp [GActionPattern.sameHead, hs])

theorem GFactPattern.sameHead_of_evalT_eq (T : GTheory Sig) {F G : GFactPattern Sig}
    {v v' : Sig.TermValuation} (h : F.evalT T v = G.evalT T v') : F.sameHead G = true := by
  unfold GFactPattern.evalT at h
  rw [T.normFact_eq, T.normFact_eq] at h
  cases F <;> cases G <;> simp only [GFactPattern.eval, GFact.mapTerms] at h <;>
    first
      | exact GFact.noConfusion rfl (heq_of_eq h)
      | rfl
      | (injection h with hs _
         simp [GFactPattern.sameHead, hs])

/-- What the registry side of the action gate says about one rule action. -/
theorem GRuleRegistry.actionsArgwiseNormal_of_mem {registry : GRuleRegistry Sig}
    {argwise : Sig.FunSym → Bool} {Q : GActionPattern Sig}
    (h : registry.actionsArgwiseNormal argwise Q = true)
    {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ registry.rules)
    {ap : GActionPattern Sig} (hap : ap ∈ lr.rule.actions) (hhead : ap.sameHead Q = true) :
    ap.argwiseNormal registry.theory.normTerm argwise = true := by
  simp only [GRuleRegistry.actionsArgwiseNormal, List.all_eq_true] at h
  have := h lr hlr ap hap
  rwa [hhead, Bool.not_true, Bool.false_or] at this

/-! #### The free carrier opens the pattern-local disjunct outright

`GTheory.free` admits every symbol and normalizes to the identity, so the pattern-local
class is *everything* there.  These are the lemmas that make the gates above no narrower
than the deleted identity-normalizing short-circuit: wherever that flag used to reduce a
gate by iota, `free_argwise` plus `argwiseAlongCert_all` now do. -/

theorem GTerm.argwiseAlongCert_all {TSig : GTermSignature} :
    ∀ t : GTerm TSig, t.argwiseAlongCert (fun _ => true) = true := by
  intro t
  induction t using GTerm.inductionOn with
  | fresh _ => rfl
  | const _ => rfl
  | func f args ih =>
      rw [GTerm.argwiseAlongCert_func, Bool.and_eq_true, List.all_eq_true]
      exact ⟨rfl, fun a ha => ih a ha⟩

theorem GTermPattern.argwiseAlongCert_all {TSig : GTermSignature} :
    ∀ p : GTermPattern TSig, p.argwiseAlongCert (fun _ => true) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ | fresh _ | const _ => rfl
  | func f args ih =>
      rw [GTermPattern.argwiseAlongCert_func, Bool.and_eq_true, List.all_eq_true]
      exact ⟨rfl, fun a ha => ih a ha⟩

theorem GTermPattern.concreteNormal_id {TSig : GTermSignature} :
    ∀ p : GTermPattern TSig, p.concreteNormal (fun t => t) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => rfl
  | fresh _ | const _ => simp
  | func f args ih => rw [GTermPattern.concreteNormal_func, List.all_eq_true]; exact ih

theorem GTermPattern.argwiseNormal_free (p : Sig.GTermPattern) :
    p.argwiseNormal (GTheory.free Sig).normTerm (GTheory.free Sig).argwise = true := by
  show (p.argwiseAlongCert (fun _ => true) && p.concreteNormal (fun t => t)) = true
  rw [GTermPattern.argwiseAlongCert_all, GTermPattern.concreteNormal_id]; rfl

theorem GFactPattern.argwiseNormal_free (F : GFactPattern Sig) :
    F.argwiseNormal (GTheory.free Sig).normTerm (GTheory.free Sig).argwise = true := by
  cases F <;>
    simp [GFactPattern.argwiseNormal, GTermPattern.argwiseNormal_free, List.all_eq_true]

theorem GActionPattern.argwiseNormal_free (A : GActionPattern Sig) :
    A.argwiseNormal (GTheory.free Sig).normTerm (GTheory.free Sig).argwise = true := by
  cases A <;>
    simp [GActionPattern.argwiseNormal, GTermPattern.argwiseNormal_free, List.all_eq_true]

/-- **No gate is narrower than the old flag.**  On a registry carrying the free theory, the
pattern-local disjunct of `certActionGate` is `true` for *every* query. -/
theorem certActionGate_free (registry : GRuleRegistry Sig)
    (h : registry.theory = GTheory.free Sig) (Q : GActionPattern Sig) :
    certActionGate registry Q = true := by
  refine Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩))
  · rw [h]; exact GActionPattern.argwiseNormal_free Q
  · rw [GRuleRegistry.actionsArgwiseNormal, List.all_eq_true]
    intro lr _
    rw [List.all_eq_true]
    intro ap _
    rw [h]
    simp [GActionPattern.argwiseNormal_free]

/-- The same for `certFactGate`. -/
theorem certFactGate_free (registry : GRuleRegistry Sig)
    (h : registry.theory = GTheory.free Sig) (F : GFactPattern Sig) :
    certFactGate registry F = true := by
  refine Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩))
  · rw [h]; exact GFactPattern.argwiseNormal_free F
  · rw [GRuleRegistry.conclusionsArgwiseNormal, List.all_eq_true]
    intro lr _
    rw [List.all_eq_true]
    intro fp _
    rw [h]
    simp [GFactPattern.argwiseNormal_free]

/-- What the registry side of the fact gate says about one rule conclusion. -/
theorem GRuleRegistry.conclusionsArgwiseNormal_of_mem {registry : GRuleRegistry Sig}
    {argwise : Sig.FunSym → Bool} {F : GFactPattern Sig}
    (h : registry.conclusionsArgwiseNormal argwise F = true)
    {lr : GLawfulProtocolRule Sig} (hlr : lr ∈ registry.rules)
    {fp : GFactPattern Sig} (hfp : fp ∈ lr.rule.conclusions) (hhead : fp.sameHead F = true) :
    fp.argwiseNormal registry.theory.normTerm argwise = true := by
  simp only [GRuleRegistry.conclusionsArgwiseNormal, List.all_eq_true] at h
  have := h lr hlr fp hfp
  rwa [hhead, Bool.not_true, Bool.false_or] at this

end Tamalean.Core
