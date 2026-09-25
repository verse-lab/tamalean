import TamaleanCore.ReplayCert
import TamaleanCore.ValuationsBridge
import TamaleanCore.Clash
import TamaleanCore.Origination
import TamaleanCore.Unify

/-!
# Structural certificate checker (Phase B verifier)

`checkActionCert`/`checkFactCert` verify a Phase-A certificate by recursing on
the **certificate structure** (not by re-searching).  At each node: the named
rule (by index) must really be a source of the query, every *other* non-clashing
producer must be covered by a sibling source (`factCoverage`, one registry scan
per node), and the node must either emit the consequent or chase a covered
premise whose sub-certificate is itself valid.

The work is therefore `O(certificate-size × registry-size)` — **linear in the
proof**.  The checker still scans the registry once per node (for coverage), but
the *number* of nodes is the certificate size, fixed by the proof; it never
re-derives or re-explores subgoals.  Contrast `checkActionQuery`, whose node
count is the *re-search tree* (up to exponential in the fuel/branching), each
node also scanning the registry — that growing, re-derived frontier is what
OOM'd.  Because this checker's cost is bounded by a fixed certificate, raising
`maxRecDepth` to handle a deep certificate is *safe* (no exponential re-search,
no OOM).  Soundness (`checkActionCert … = true → property`) is proved once,
generically, against the same verified primitives as `checkActionQuery`.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-- Rule `lr` emits the consequent `C` directly under bindings `σ` (with the
emitted action's metas covered by the matched source's metas). -/
def emitsC (lr : GLawfulProtocolRule Sig) (σ : Bindings Sig)
    (srcMetas : List TermMetaId) (C : GActionPattern Sig) : Bool :=
  lr.rule.actions.any fun a2 =>
    a2.metas.all (· ∈ srcMetas) && decide (a2.subst σ.toSubst = C)

-- ============================================================================
-- The carrier gate
-- ============================================================================

/-! ### The carrier gate

Coverage — "every registry conclusion either clashes the query or is named by a sibling
source" — is a statement about *syntactic* matching of patterns, so it needs the step's
stored (normalized) instance and the pattern's plain instance to agree.  A carrier that
folds a model's `equations:` into itself gives that on **destructor-free** terms, which is
all a trace ever carries, provided

* the carrier is **structural at constructors** (`constructorStructural`);
* the registry is **variable-originating** (`groundedCert`), so a step's normalized
  valuation is destructor-free at every meta a conclusion or an action can mention; and
* the **query** is constructor-built.

Both of those are carrier-wide.  On a carrier that genuinely normalizes — the AC/tower
carriers of the equational builtins — `constructorStructural` is `false`, and the two
disjuncts refuse *every* query, even `Gen(?0, ?1)`, which mentions no theory symbol at all.
The third disjunct is **pattern-local** (the route `DerivedSources.anchoredGateAlong`
takes for the anchored `KD` source): it asks only about the symbols that occur in the
query and in the registry patterns the soundness proof reads at the normalized valuation.

* The carrier is argument-wise at every symbol `argwise` admits — the carrier-side law
  `GTheory.ArgwiseFuncs`, supplied per theory (`GTheory.ofRTheory_argwiseFuncs` at
  `R.isOpaque`, `GTheory.ofACSpec_argwiseFuncs` at the spec's undeclared symbols).  The
  gate reads the carrier's own `argwise`, whose law is the theory's `argwise_sound` field
  (`GTheory.argwiseFuncs_self`), so the gate stays a plain `Bool` on the registry,
  evaluated by `decide` inside stored plans with every call site and arity unchanged.
* A pattern is in the class (`GTermPattern.argwiseNormal`) when every symbol it mentions
  is admitted **and every `concrete` subterm is a normal form of the carrier** — decided by
  the carrier's own `normTerm`, exactly as `clashNormalized` already does.  The second
  half is what makes the class sound without any atom law on `GTheory`: at the default it
  is the metavariable-and-normal-atom patterns, which is precisely where `Gen(?0, ?1)`,
  `K(?1)` and `Fr(?1)` live.
* The registry side is only what the proof evaluates: for an action query the **actions
  with the query's head** (the emitter of an observed instance has that head, since
  `normAction` is term-wise), for a fact query the conclusions with its head.

The gate is therefore the destructor-free triple *or* that pattern-local condition.  The
free theory is argument-wise at every symbol and normalizes to the identity, so the second
disjunct is `true` there for every query (`certActionGate_free`, `certFactGate_free`) — a
free model passes exactly as it did under the deleted identity-normalizing flag.
`certActionGate`/`certFactGate` **are** the gates the reduction checker uses
(`Refutation.Checker.sharpActionGate`/`sharpFactGate`, `certActionGate_eq`/
`sharpFactGate_eq` in `CertCheckSound`, by `rfl`), which is also where the disjuncts are
cashed in; `lineageCoverCheck` (`LineageCheck`) consumes `certFactGate` too.  The checks
are re-stated here rather than imported because `GRuleRegistry.groundedB` and
`GTermPattern.argwiseAlong` are defined downstream of this file.
-/

/-- Variable origination for a whole registry.  Definitionally `GRuleRegistry.groundedB`
(`CertCheckSound.groundedCert_eq`), inlined because `GProtocolRule.grounded` is defined in
a module that imports this one. -/
def GRuleRegistry.groundedCert (registry : GRuleRegistry Sig) : Bool :=
  registry.rules.all fun lr =>
    (lr.rule.conclusions.flatMap GFactPattern.metas
        ++ lr.rule.actions.flatMap GActionPattern.metas).all fun m =>
      decide (m ∈ lr.rule.premises.flatMap GFactPattern.metas ∨
        m ∈ lr.rule.sideConditions.filterMap fun c =>
          match c with
          | .isFresh (.metaVar m') => some m'
          | .isConst (.metaVar m') => some m'
          | _ => none)



/-! #### The pattern-local class

`GTerm.argwiseAlongCert`/`GTermPattern.argwiseAlongCert` are `DerivedSources.argwiseAlong`
verbatim (`CertCheckSound.argwiseAlongCert_eq`): every function symbol occurring in the
term — inside a `concrete` subterm too — satisfies `argwise`; metavariables and atoms pass.
`concreteNormal` adds the atom side, decided on the carrier. -/

namespace GTerm

variable {TSig : GTermSignature}

mutual

/-- Every function symbol in the ground term satisfies `argwise`; atoms pass. -/
def argwiseAlongCert (argwise : TSig.FunSym → Bool) : GTerm TSig → Bool
  | .fresh _ => true
  | .const _ => true
  | .func f args => argwise f && argwiseAlongListCert argwise args

def argwiseAlongListCert (argwise : TSig.FunSym → Bool) : List (GTerm TSig) → Bool
  | [] => true
  | t :: ts => argwiseAlongCert argwise t && argwiseAlongListCert argwise ts

end

@[simp] lemma argwiseAlongListCert_eq (argwise : TSig.FunSym → Bool) (ts : List (GTerm TSig)) :
    argwiseAlongListCert argwise ts = ts.all (argwiseAlongCert argwise) := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [argwiseAlongListCert, ih]

@[simp] lemma argwiseAlongCert_fresh (argwise : TSig.FunSym → Bool) (n : Nat) :
    (fresh (TSig := TSig) n).argwiseAlongCert argwise = true := rfl

@[simp] lemma argwiseAlongCert_const (argwise : TSig.FunSym → Bool) (s : String) :
    (const (TSig := TSig) s).argwiseAlongCert argwise = true := rfl

@[simp] lemma argwiseAlongCert_func (argwise : TSig.FunSym → Bool) (f : TSig.FunSym)
    (args : List (GTerm TSig)) :
    (func f args).argwiseAlongCert argwise = (argwise f && args.all (argwiseAlongCert argwise)) := by
  rw [show (func f args).argwiseAlongCert argwise
        = (argwise f && argwiseAlongListCert argwise args) from rfl,
      argwiseAlongListCert_eq]

end GTerm

namespace GTermPattern

variable {TSig : GTermSignature}

mutual

/-- Every function symbol in the pattern — inside `concrete` subterms too — satisfies
`argwise`; metavariables and atoms pass. -/
def argwiseAlongCert (argwise : TSig.FunSym → Bool) : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete t => t.argwiseAlongCert argwise
  | .func f args => argwise f && argwiseAlongListCert argwise args

def argwiseAlongListCert (argwise : TSig.FunSym → Bool) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => argwiseAlongCert argwise p && argwiseAlongListCert argwise ps

end

@[simp] lemma argwiseAlongListCert_eq (argwise : TSig.FunSym → Bool)
    (ps : List (GTermPattern TSig)) :
    argwiseAlongListCert argwise ps = ps.all (argwiseAlongCert argwise) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [argwiseAlongListCert, ih]

@[simp] lemma argwiseAlongCert_metaVar (argwise : TSig.FunSym → Bool) (id : TermMetaId) :
    (metaVar (TSig := TSig) id).argwiseAlongCert argwise = true := rfl

@[simp] lemma argwiseAlongCert_concrete (argwise : TSig.FunSym → Bool) (t : GTerm TSig) :
    (concrete t).argwiseAlongCert argwise = t.argwiseAlongCert argwise := rfl

@[simp] lemma argwiseAlongCert_func (argwise : TSig.FunSym → Bool) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (func f args).argwiseAlongCert argwise
      = (argwise f && args.all (argwiseAlongCert argwise)) := by
  rw [show (func f args).argwiseAlongCert argwise
        = (argwise f && argwiseAlongListCert argwise args) from rfl,
      argwiseAlongListCert_eq]

mutual

/-- Every `concrete` subterm of the pattern is a fixed point of `nrm` — decided by
running the carrier's normalizer on it, as `clashNormalized` does.  This is the atom side
of the pattern-local class: no law about atoms is assumed of the carrier. -/
def concreteNormal (nrm : GTerm TSig → GTerm TSig) : GTermPattern TSig → Bool
  | .metaVar _ => true
  | .concrete t => decide (nrm t = t)
  | .func _ args => concreteNormalList nrm args

def concreteNormalList (nrm : GTerm TSig → GTerm TSig) : List (GTermPattern TSig) → Bool
  | [] => true
  | p :: ps => concreteNormal nrm p && concreteNormalList nrm ps

end

@[simp] lemma concreteNormalList_eq (nrm : GTerm TSig → GTerm TSig)
    (ps : List (GTermPattern TSig)) :
    concreteNormalList nrm ps = ps.all (concreteNormal nrm) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [concreteNormalList, ih]

@[simp] lemma concreteNormal_metaVar (nrm : GTerm TSig → GTerm TSig) (id : TermMetaId) :
    (metaVar (TSig := TSig) id).concreteNormal nrm = true := rfl

@[simp] lemma concreteNormal_concrete (nrm : GTerm TSig → GTerm TSig) (t : GTerm TSig) :
    (concrete t).concreteNormal nrm = decide (nrm t = t) := rfl

@[simp] lemma concreteNormal_func (nrm : GTerm TSig → GTerm TSig) (f : TSig.FunSym)
    (args : List (GTermPattern TSig)) :
    (func f args).concreteNormal nrm = args.all (concreteNormal nrm) := by
  rw [show (func f args).concreteNormal nrm = concreteNormalList nrm args from rfl,
      concreteNormalList_eq]

/-- **The pattern-local class**: built from symbols `argwise` admits, with every `concrete`
subterm a normal form of `nrm`.  Under `GTheory.ArgwiseFuncs` normalization commutes with
instantiation on it (`GTermPattern.normTerm_eval_of_argwiseNormal`). -/
def argwiseNormal (nrm : GTerm TSig → GTerm TSig) (argwise : TSig.FunSym → Bool)
    (p : GTermPattern TSig) : Bool :=
  p.argwiseAlongCert argwise && p.concreteNormal nrm

@[simp] lemma argwiseNormal_metaVar (nrm : GTerm TSig → GTerm TSig)
    (argwise : TSig.FunSym → Bool) (id : TermMetaId) :
    (metaVar (TSig := TSig) id).argwiseNormal nrm argwise = true := rfl

end GTermPattern

namespace GFactPattern

/-- Every term argument of the fact pattern is in the pattern-local class. -/
def argwiseNormal (nrm : Sig.GTerm → Sig.GTerm) (argwise : Sig.FunSym → Bool) :
    GFactPattern Sig → Bool
  | .In t | .Out t | .Fr t | .KD t | .KU t => t.argwiseNormal nrm argwise
  | .ProtoFact _ args => args.all (GTermPattern.argwiseNormal nrm argwise)

/-- Same constructor and, for a protocol fact, the same symbol — what an instance of one
can share with an instance of the other modulo a term-wise normalizer. -/
def sameHead : GFactPattern Sig → GFactPattern Sig → Bool
  | .In _, .In _ | .Out _, .Out _ | .Fr _, .Fr _ | .KD _, .KD _ | .KU _, .KU _ => true
  | .ProtoFact s _, .ProtoFact t _ => decide (s = t)
  | _, _ => false

end GFactPattern

namespace GActionPattern

/-- Every term argument of the action pattern is in the pattern-local class. -/
def argwiseNormal (nrm : Sig.GTerm → Sig.GTerm) (argwise : Sig.FunSym → Bool) :
    GActionPattern Sig → Bool
  | .Fresh t | .K t | .KU t => t.argwiseNormal nrm argwise
  | .ProtoAction _ args => args.all (GTermPattern.argwiseNormal nrm argwise)

/-- Same constructor and, for a protocol action, the same symbol. -/
def sameHead : GActionPattern Sig → GActionPattern Sig → Bool
  | .Fresh _, .Fresh _ | .K _, .K _ | .KU _, .KU _ => true
  | .ProtoAction s _, .ProtoAction t _ => decide (s = t)
  | _, _ => false

end GActionPattern

/-- **Registry side, actions**: every rule action with the query's head is in the
pattern-local class.  Only those can emit an instance of the query, and the emitter's
pattern is what the soundness proof reads at the normalized valuation. -/
def GRuleRegistry.actionsArgwiseNormal (registry : GRuleRegistry Sig)
    (argwise : Sig.FunSym → Bool) (Q : GActionPattern Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.actions.all fun ap =>
    !ap.sameHead Q || ap.argwiseNormal registry.theory.normTerm argwise

/-- **Registry side, facts**: every rule conclusion with the query's head is in the
pattern-local class. -/
def GRuleRegistry.conclusionsArgwiseNormal (registry : GRuleRegistry Sig)
    (argwise : Sig.FunSym → Bool) (F : GFactPattern Sig) : Bool :=
  registry.rules.all fun lr => lr.rule.conclusions.all fun fp =>
    !fp.sameHead F || fp.argwiseNormal registry.theory.normTerm argwise

/-- The carrier gate for an **action** query: the destructor-free triple, or the
pattern-local condition along `argwise` (see the section docstring).  The trailing parameter
defaults to the carrier's own `argwise`, which is `fun _ => true` for the free theory — so
the gate is vacuously open exactly where the deleted identity-normalizing flag used to
short-circuit it (`GTermPattern.argwiseAlongCert_all`). -/
def certActionGate (registry : GRuleRegistry Sig) (Q : GActionPattern Sig)
    (argwise : Sig.FunSym → Bool := registry.theory.argwise) : Bool :=
  (registry.theory.constructorStructural && registry.groundedCert && Q.constructorOnly)
    || (Q.argwiseNormal registry.theory.normTerm argwise
          && registry.actionsArgwiseNormal argwise Q)

/-- The carrier gate for a **fact** query: the same disjunction, with the registry side
reading the same-head *conclusions*.  `lineageCoverCheck` (`LineageCheck`) and the
certificate checker's `factCoverage` both consume it. -/
def certFactGate (registry : GRuleRegistry Sig) (F : GFactPattern Sig)
    (argwise : Sig.FunSym → Bool := registry.theory.argwise) : Bool :=
  (registry.theory.constructorStructural && registry.groundedCert && F.constructorOnly)
    || (F.argwiseNormal registry.theory.normTerm argwise
          && registry.conclusionsArgwiseNormal argwise F)

/-! #### What the pattern-local class buys

The carrier-side obligation, its trivial and per-theory instances, and the one law the
soundness proofs consume: on the class, normalizing an instance is instantiating at the
normalized valuation.  Stated here (upstream of `DerivedSources`) so both checkers can use
it; `CertCheckSound`/`RefutationChecker` package it as a `DerivedSources.PatternLaw`. -/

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
not mention, and its concrete subterms are normal forms by the decided check. -/
theorem GTermPattern.normTerm_eval_of_argwiseNormal (T : GTheory Sig)
    {argwise : Sig.FunSym → Bool} (hfun : T.ArgwiseFuncs argwise) (ρ : Sig.TermValuation) :
    ∀ p : Sig.GTermPattern, p.argwiseNormal T.normTerm argwise = true →
      T.normTerm (p.eval ρ) = p.eval (fun m => T.normTerm (ρ m)) := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar m => intro _; rfl
  | concrete t =>
      intro ht
      simp only [GTermPattern.argwiseNormal, GTermPattern.concreteNormal_concrete,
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
  | metaVar _ => rfl
  | concrete t => exact GTerm.argwiseAlongCert_all t
  | func f args ih =>
      rw [GTermPattern.argwiseAlongCert_func, Bool.and_eq_true, List.all_eq_true]
      exact ⟨rfl, fun a ha => ih a ha⟩

theorem GTermPattern.concreteNormal_id {TSig : GTermSignature} :
    ∀ p : GTermPattern TSig, p.concreteNormal (fun t => t) = true := by
  intro p
  induction p using GTermPattern.inductionOn with
  | metaVar _ => rfl
  | concrete t => simp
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

-- ============================================================================
-- Coverage: every non-clashing producer is named by some sibling source
-- ============================================================================

/-- A fact source naming rule `j` with matched conclusion `fp`. -/
def FactSource.covers (j : Nat) (fp : GFactPattern Sig) : FactSource Sig → Bool
  | .emit i src | .chase i src _ _ => decide (i = j) && decide (src = fp)

/-- An action source naming rule `j` with matched action `ap`. -/
def ActionSource.covers (j : Nat) (ap : GActionPattern Sig) : ActionSource Sig → Bool
  | .emit i src | .chase i src _ _ => decide (i = j) && decide (src = ap)

/-- Every conclusion in the registry either clashes the fact query `F`, or
matches it and is covered by some source in `cert`. -/
def factCoverage (registry : GRuleRegistry Sig) (F : GFactPattern Sig)
    (cert : FactCert Sig) : Bool :=
  certFactGate registry F &&
  (List.range registry.rules.length).all fun j =>
    match registry.rules[j]? with
    | none => true
    | some lr => lr.rule.conclusions.all fun fp =>
        fp.clash F || ((matchFactPat fp F []).isSome && cert.any (FactSource.covers j fp))

/-- Every registry action either clashes the action query `Q`, or matches it and
is covered by some source in `cert`. -/
def actionCoverage (registry : GRuleRegistry Sig) (Q : GActionPattern Sig)
    (cert : ActionCert Sig) : Bool :=
  certActionGate registry Q &&
  (List.range registry.rules.length).all fun j =>
    match registry.rules[j]? with
    | none => true
    | some lr => lr.rule.actions.all fun ap =>
        ap.clash Q || ((matchActionPat ap Q []).isSome && cert.any (ActionSource.covers j ap))

-- ============================================================================
-- The structural checker
-- ============================================================================

mutual

/-- Validity of one fact source against fact query `F`. -/
def checkFactSource (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (F : GFactPattern Sig) : FactSource Sig → Bool
  | .emit i src =>
    match registry.rules[i]? with
    | none => false
    | some lr =>
      match matchFactPat src F [] with
      | none => false
      | some σ => decide (src ∈ lr.rule.conclusions) && emitsC lr σ src.metas C
  | .chase i src premise sub =>
    match registry.rules[i]? with
    | none => false
    | some lr =>
      match matchFactPat src F [] with
      | none => false
      | some σ =>
        decide (src ∈ lr.rule.conclusions) && decide (premise ∈ lr.rule.premises)
          && factCoverage registry (chaseFactQuery C F σ premise) sub
          && checkFactSourceList registry C (chaseFactQuery C F σ premise) sub

/-- Every source in a fact certificate is valid. -/
def checkFactSourceList (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (F : GFactPattern Sig) : List (FactSource Sig) → Bool
  | [] => true
  | s :: ss => checkFactSource registry C F s && checkFactSourceList registry C F ss

end

/-- A fact query `F` is certified: coverage of all producers + every source valid. -/
def checkFactCert (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (F : GFactPattern Sig) (cert : FactCert Sig) : Bool :=
  factCoverage registry F cert && checkFactSourceList registry C F cert

/-- Validity of one action source against the antecedent query `Q`. -/
def checkActionSource (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (Q : GActionPattern Sig) : ActionSource Sig → Bool
  | .emit i src =>
    match registry.rules[i]? with
    | none => false
    | some lr =>
      match matchActionPat src Q [] with
      | none => false
      | some σ => decide (src ∈ lr.rule.actions) && emitsC lr σ src.metas C
  | .chase i src premise sub =>
    match registry.rules[i]? with
    | none => false
    | some lr =>
      match matchActionPat src Q [] with
      | none => false
      | some σ =>
        decide (src ∈ lr.rule.actions) && decide (premise ∈ lr.rule.premises)
          && factCoverage registry (chaseFactQueryA C Q σ premise) sub
          && checkFactSourceList registry C (chaseFactQueryA C Q σ premise) sub

/-- The top-level certificate for `A(vars) @ i ⟹ ∃ #j, C(vars) @ j`. -/
def checkActionCert (registry : GRuleRegistry Sig) (C : GActionPattern Sig)
    (Q : GActionPattern Sig) (cert : ActionCert Sig) : Bool :=
  actionCoverage registry Q cert && (cert.all (checkActionSource registry C Q ·))

end TamaleanCore
