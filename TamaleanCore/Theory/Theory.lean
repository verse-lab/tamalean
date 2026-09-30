import TamaleanCore.Theory.Clash
import TamaleanCore.Theory.ClashGated
import TamaleanCore.Theory.ACNormalizeSpec
import TamaleanCore.Theory.NormalizationSpec
import TamaleanCore.Theory.FreshSubst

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

`GTheory.free` is the default.  `GTheory.ofACSpec` installs the certified AC/tower
spine normalizer for any `AC.ACSpec`; `GTheory.ofNormalizer` / `ofNormalizerWeak` accept
any certified user normalizer.  Concrete equational theories (DH, xor, multiset) are
instances of these constructors and live in a separate theory library, which imports
this one and is never imported by it; for example the DH carrier is
`ofACSpec (AC.towerSpec₁ exp)`.

The operational semantics wires this carrier into `GStep.premise` / `.label` /
`.conclusion`; valid transitions require the step and registry to use the same theory.
Consequently every observable fact and action in a valid trace, and every fact in its
reachable states, is normalized.  (`GStep.valuation` is retained as the rule-instance
witness; it is not an observable state or label payload.)  Boundary APIs normalize
queries before membership, and formula/constraint equality compares normal forms, so
reasoning modulo the theory reduces to ordinary syntactic reasoning over canonical
terms.

The exception is valuation recovery by syntactic pattern matching.  That free-algebra
argument is unsound for non-trivial theories, so the reduction gates read
`constructorStructural` and `argwise` to decide where it *is* sound; theory-aware
reductions use normalized evaluation, normalized argument equations, and `clashTerm`
instead.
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

/-- The **strong** freshness law: normalizing a function application never yields a fresh
name.  Holds for the free theory and pure AC, but is falsified by every unit law
(`x ⊕ 0 = x` at `x := ~n`) and every destructor equation (`extract(sign(m,k)) = m`). -/
def NormFuncNotFresh {TSig : GTermSignature} (nrm : GTerm TSig → GTerm TSig) : Prop :=
  ∀ f args, ¬ (nrm (.func f args)).IsFresh

/-- The **weak** freshness law every theory satisfies: normalization may EXPOSE a fresh atom
already present in an argument; it never INVENTS one. -/
def NormFreshOccurs {TSig : GTermSignature} (nrm : GTerm TSig → GTerm TSig) : Prop :=
  ∀ f args n, nrm (.func f args) = .fresh n → ∃ a ∈ args, (GTerm.fresh n).IsSubterm (nrm a)

/-- The weak law, generalized from fresh atoms to every **alien-headed** result.  Applying
a symbol *of the theory* (`inTheory f = true`) never produces a term headed by a symbol
*outside* it unless that term already sat inside an argument: rewrite rules mention only
the theory's own symbols and variables, so an alien head can only come from an argument.

This is what a `KU` source analysis needs once the theory has collapse rules.  With
`exp(x, one) = x`, or `(h(a) ⊕ k) ⊕ k = h(a)`, a construction step headed by a theory
symbol can conclude `KU(h(a))`; this law says the only way is that `h(a)` was a subterm of
a premise.  A proof obligation, discharged per theory. -/
def NormOpaqueOccurs {TSig : GTermSignature} (nrm : GTerm TSig → GTerm TSig)
    (inTheory : TSig.FunSym → Bool) : Prop :=
  ∀ f args, inTheory f = true → ∀ g bs, nrm (.func f args) = .func g bs →
    inTheory g = false → ∃ a ∈ args, (GTerm.func g bs).IsSubterm (nrm a)

/-- The strong law implies the weak one. -/
theorem NormFreshOccurs.of_not_fresh {TSig : GTermSignature} {nrm : GTerm TSig → GTerm TSig}
    (h : NormFuncNotFresh nrm) : NormFreshOccurs nrm := by
  intro f args n hn
  exact absurd (hn ▸ (trivial : (GTerm.fresh n : GTerm TSig).IsFresh)) (h f args)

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
  /-- Normalization may expose a fresh atom already present in an argument, but
  never invents one.  (The weak law; every equational theory satisfies it.) -/
  normFreshOccurs : NormFreshOccurs normTerm := by
    intro f args n h; simp at h
  /-- The normalizer never collapses a constructor to a fresh atom.  Unlocks closer
  disjuncts 4 and 7 and the attacker's constructor-freshness argument. -/
  freshSafe : Bool := false
  freshSafe_sound : freshSafe = true → NormFuncNotFresh normTerm := by
    intro h; simp at h
  /-- Equality of normalized arguments is a congruence for function
  application.  This is the exact law needed to rewrite a subterm modulo the
  equational theory while keeping the surrounding term well-defined. -/
  normFunc_congr : ∀ f as bs, as.map normTerm = bs.map normTerm →
    normTerm (.func f as) = normTerm (.func f bs)
  normFact_eq : ∀ f, normFact f = f.mapTerms normTerm := by
    intro f; cases f <;> simp [GFact.mapTerms]
  normAction_eq : ∀ a, normAction a = a.mapTerms normTerm := by
    intro a; cases a <;> simp [GAction.mapTerms]
  /-- **The conditional law.**  Normalization fixes the atoms and is argument-wise at every
  non-destructor symbol.  Two consequences the checker lives on: it is the *identity* on
  destructor-free terms, and — by the trace invariant (`DestructorFree.lean`) — every term
  the checker ever sees is destructor-free.  This is what the reduction gates really ask for.
  A destructor layer over a free base sets it `true`; an AC carrier cannot (`pair(b,a)`
  reorders).

  Stated inline rather than as `GTheory.ConstructorStructural`, which is downstream. -/
  constructorStructural : Bool := false
  constructorStructural_sound : constructorStructural = true →
      (∀ n, normTerm (.fresh n) = .fresh n)
        ∧ (∀ c, normTerm (.const c) = .const c)
        ∧ (∀ f : Sig.FunSym, Sig.isDestructor f = false → ∀ args : List Sig.GTerm,
            normTerm (.func f args) = .func f (args.map normTerm)) := by
    intro h
    simp at h
  /-- **The argument-wise gate.**  The symbols at which normalization commutes with the
  arguments.  This is what the pattern-local reduction gates actually read, so a carrier
  that admits its constructors here keeps the sharp reductions without having to claim
  that normalization is the identity.  The free theory admits every symbol; an AC carrier
  admits everything outside its declared symbols; a rewrite carrier admits its opaque
  symbols.  Defaults to admitting nothing, which asks the carrier for nothing.

  Stated inline rather than as `GTheory.ArgwiseFuncs`, which is downstream. -/
  argwise : Sig.FunSym → Bool := fun _ => false
  argwise_sound : ∀ f : Sig.FunSym, argwise f = true → ∀ args : List Sig.GTerm,
      normTerm (.func f args) = .func f (args.map normTerm) := by
    intro f h
    simp at h
  /-- Algebra-aware term non-coincidence.  A user-supplied normalizer gets the
  closed-term fallback automatically; theories can install a stronger verified
  test (as the AC carrier `ofACSpec` does). -/
  clashTerm : Sig.GTermPattern → Sig.GTermPattern → Bool :=
    GTermPattern.clashNormalized normTerm
  clashTerm_sound : ∀ {p q}, clashTerm p q = true → ∀ tv tv',
      normTerm (p.eval tv) ≠ normTerm (q.eval tv')
  /-- **The open-comparison gate.**  Whether two *open* terms may be compared by
  normalizing encodings in which each metavariable is a reserved fresh atom
  (`Refutation.Checker.openEq`).  Sound exactly when equality of normal forms survives
  putting terms back in for fresh atoms (`Normalization.FreshSubstStable`), which every
  faithful carrier for fresh-free equations satisfies.  Defaults to off, which asks the
  carrier for nothing. -/
  openSubst : Bool := false
  openSubst_sound : openSubst = true → Normalization.FreshSubstStable normTerm := by
    intro h
    simp at h
  /-- Under the open-comparison gate normalization also fixes atoms, as every `norm`-built
  carrier does, so an encoding atom stays an atom (`Refutation.Checker.openSortClash`). -/
  openAtoms_sound : openSubst = true →
      (∀ n, normTerm (.fresh n) = .fresh n) ∧ ∀ c, normTerm (.const c) = .const c := by
    intro h
    simp at h
  /-- **The alien-head law.**  The symbols foreign to the theory: normalization at a symbol
  that is not foreign yields a foreign-headed result only by exposing a subterm of a
  normalized argument (`NormOpaqueOccurs`).  With it, the checker can rule out that a theory
  term over atoms equals, say, a signature (`Refutation.Checker.sortedClash`).  Defaults to
  "every symbol is foreign", for which the law says nothing and asks the carrier for
  nothing. -/
  alienOpaque : Sig.FunSym → Bool := fun _ => true
  alienOpaque_sound : NormOpaqueOccurs normTerm (fun f => !alienOpaque f) := by
    intro f _ hf
    simp at hf

namespace GTheory

/-- **The free theory**: no equations, every normalizer definitionally the identity. -/
def free (Sig : GProtocolSignature) : GTheory Sig where
  freshSafe := true
  freshSafe_sound := fun _ => by intro f args; simp [GTerm.IsFresh]
  normFunc_congr := by simp_all
  constructorStructural := true
  constructorStructural_sound := fun _ =>
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ args => by simp⟩
  argwise := fun _ => true
  argwise_sound := fun _ _ _ => by simp
  clashTerm := GTermPattern.clash
  clashTerm_sound := by
    intro p q h tv tv'
    exact GTermPattern.clash_sound h tv tv'
  openSubst := true
  openSubst_sound := fun _ => Normalization.freshSubstStable_id
  openAtoms_sound := fun _ => ⟨fun _ => rfl, fun _ => rfl⟩

@[simp] theorem free_normTerm (t : Sig.GTerm) : (free Sig).normTerm t = t := rfl
@[simp] theorem free_normFact (f : GFact Sig) : (free Sig).normFact f = f := rfl
@[simp] theorem free_normAction (a : GAction Sig) : (free Sig).normAction a = a := rfl

/-- **The AC engine as a theory carrier.**  Built directly — *not* via `ofNormalizer`,
which hardwires the weak closed-term-only `clashNormalized` and would discard the
gated `acClash`.  Pure AC (and the tower fragment) has no unit law, so the strong
`normFunc_not_fresh` holds.  `constructorStructural` stays at its `false` default: the
carrier-wide free-algebra checks must stay closed for a non-trivial theory, and `argwise`
admits exactly the symbols outside the declared AC/tower ones. -/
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
  openSubst := Normalization.Equations.freshFree A.equations
  openSubst_sound := fun h =>
    Normalization.IsNormalizingFor.freshSubstStable (AC.acNorm_isNormalizingFor A) h
  openAtoms_sound := fun _ => ⟨fun n => by simp [AC.acNorm], fun c => by simp [AC.acNorm]⟩

/-- Outside the declared AC/tower symbols, the AC carrier normalizes argumentwise. -/
theorem ofACSpec_normFunc_argwise (A : AC.ACSpec Sig.toGTermSignature) {f : Sig.FunSym}
    (h : A.declFor f = none) (args : List Sig.GTerm) :
    (ofACSpec A).normTerm (.func f args) = .func f (args.map (ofACSpec A).normTerm) :=
  AC.acNorm_func_id A f args (Or.inl h)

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
  normFreshOccurs := .of_not_fresh func_not_fresh
  freshSafe := true
  freshSafe_sound := fun _ => func_not_fresh
  normFunc_congr := func_congr
  normFact_eq := fun _ => rfl
  normAction_eq := fun _ => rfl
  clashTerm := GTermPattern.clashNormalized nrm
  clashTerm_sound := GTermPattern.clashNormalized_sound nrm

/-- Like `ofNormalizer`, but only under the **weak** freshness law `NormFreshOccurs`
(unit laws, destructor equations).  The theory is not `freshSafe`, so the closer
disjuncts that rest on the strong law stay disabled. -/
def ofNormalizerWeak (nrm : Sig.GTerm → Sig.GTerm)
    (idempotent : ∀ t, nrm (nrm t) = nrm t)
    (fresh_occurs : NormFreshOccurs nrm)
    (func_congr : ∀ f as bs, as.map nrm = bs.map nrm →
      nrm (.func f as) = nrm (.func f bs)) : GTheory Sig where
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

/-- The theory satisfies the strong freshness law. -/
def FreshSafe (T : GTheory Sig) : Prop := NormFuncNotFresh T.normTerm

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
      · simp only [GTermPattern.replaceP, hp, ite_true, GTermPattern.evalT]
        simpa [← hp] using h.symm
      · simp [GTermPattern.replaceP, hp]
  | concrete t =>
      by_cases hp : (GTermPattern.concrete t : Sig.GTermPattern) = src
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


end TamaleanCore
