import TamaleanCore.Normalized.FormulaInst
import TamaleanCore.Normalized.ModuloTheory

/-!
# Redundancy criteria and non-redundant traces

Tamarin's constraint solver does not search every trace of a protocol.  It rules out classes of
attacker derivations for which an equivalent derivation always remains: a pair the attacker
coerced from a deconstructed one, say, could as well have been built from its components.  Such a
class is described here by a **redundancy criterion**, and the traces a model's criteria keep are
its **non-redundant** traces.  Tamarin's normal-form conditions (CSF'12, §V-C, N1–N7) are
redundancy criteria in this sense, and its normal dependency graphs are the non-redundant traces.

A model declares its criteria (`RedundancyCriteria`, registered as a `HasRedundancyCriteria`
instance).  They are built from `RedundancyCriteria.none` one criterion at a time
(`RedundancyCriteria.extend`), each a `RedundancyStep`: the criterion together with its
**redundancy elimination**, a pass that turns every valid trace meeting the earlier criteria into
one that also meets the new criterion.  An author proves trace-level facts only: the pass keeps
traces valid, establishes the criterion, keeps the earlier criteria (the composition obligation),
and keeps the labels that are not `KU` actions, in order (`GDetailedTrace.kuFreeLabels`).  No
formula appears.

For a *bridgeable* formula (`TraceFormula.bridgeableB`: no `KU` action, every time quantifier
guarded by an action, closed) this is enough to make holding on every trace and holding on every
non-redundant trace the same: such a formula sees only the labels an elimination keeps (CSF'12,
Lemma 19).  The criteria therefore only affect proof search: the refutation tactics may refute a
bridgeable lemma over non-redundant traces, where the checker can use what the criteria rule out
(`RedundancyChecker`).  Soundness never depends on which criteria a model declares.  The bridge
for criteria in general needs that invariance lemma; it is proved here for criteria whose
elimination changes no trace (`holds_iff_of_eliminate_id`), which includes `none`.

The three readings of a trace formula, each over its own set of traces (the *layers*):

1. **every trace, modulo the equations**: `ModuloTheory.Holds registry φ` (`TraceFormula.HoldsE`),
   over `E`-classes, with no normalizer in the statement.  Every lemma states this, whether it is
   written with `tamarinProperty`, read from a `.spthy` file, or stated by hand.
2. **every normalized trace**: `TraceFormula.Holds`/`Sat`, the traces the checker computes with,
   equivalent to the first for every formula (`ModuloTheory.holds_iff`).
3. **every non-redundant trace**: `TraceFormula.HoldsNonRedundant`/`SatNonRedundant`, the
   normalized traces the criteria keep.  `ModuloTheory.HoldsNonRedundant`/`SatNonRedundant` state
   it over the model's own criteria.

A statement of the third kind is written by hand, and only as a fallback: to prove a lemma that
mentions `KU` in Tamarin's exact reading.  For a formula that is not bridgeable the readings can
differ.
-/

namespace TamaleanCore

variable {Sig : GProtocolSignature}

/-! ## Valid traces and the labels a bridgeable formula reads -/

/-- The traces every statement quantifies over: valid, and fresh-unique. -/
abbrev GRuleRegistry.ValidTrace (registry : GRuleRegistry Sig) (dt : GDetailedTrace Sig) :
    Prop :=
  registry.DetailedTraces dt ∧ dt.FreshUnique

/-- An action of the attacker's construction knowledge, `KU(t)`. -/
def GAction.isKU : GAction Sig → Bool
  | .KU _ => true
  | .Fresh _ | .K _ | .ProtoAction _ _ => false

/-- The labels of a trace once its `KU` actions and then its silent steps are dropped: the labels
that are not `KU` actions, in order.  A redundancy elimination keeps them. -/
def GDetailedTrace.kuFreeLabels (dt : GDetailedTrace Sig) : List (ActionLabel Sig) :=
  (dt.map fun st => st.label.filter fun a => a.isKU = false).filter (· ≠ 0)

/-! ## The bridge's side condition

The formulas that cannot tell a trace from the non-redundant trace its redundancy elimination
yields: no `KU` action, every time quantifier guarded, closed.  An elimination only adds and drops
`KU` labels and silent steps, which such a formula cannot see (for guarded formulas, CSF'12,
Lemma 19).  The check is on the negation normal form the checker reads a formula in, and is
decided by evaluation. -/

/-- An action pattern of the attacker's construction knowledge, `KU(t)`. -/
def GActionPattern.isKU : GActionPattern Sig → Bool
  | .KU _ => true
  | .Fresh _ | .K _ | .ProtoAction _ _ => false

/-- The formula has an action atom `KU(t) @ i`. -/
def TraceFormula.mentionsKU : TraceFormula Sig → Bool
  | .tt | .ff | .tLt _ _ | .tEq _ _ | .mEq _ _ => false
  | .action A _ => A.isKU
  | .neg φ | .allM _ _ φ | .exM _ _ φ | .allT _ φ | .exT _ φ => φ.mentionsKU
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.mentionsKU || ψ.mentionsKU

namespace NNFFormula

/-- A positive action atom `A @ i` among the conjuncts of `φ`, looking through further
existential quantifiers: the guard of `∃ #i. φ`.  A quantifier that binds `i` again hides the
atoms below it. -/
def posGuard (i : TimeMetaId) : NNFFormula Sig → Bool
  | .atom true (.action _ j) => j == i
  | .and a b => a.posGuard i || b.posGuard i
  | .exM _ _ body => body.posGuard i
  | .exT j body => j != i && body.posGuard i
  | _ => false

/-- A negative action atom `¬ A @ i` among the disjuncts of `φ`, looking through further
universal quantifiers: the guard of `∀ #i. φ`, whose negation normal form reads Tamarin's
`∀ #i. A @ i ∧ … ⇒ ψ` as `∀ #i. ¬ A @ i ∨ … ∨ ψ`. -/
def negGuard (i : TimeMetaId) : NNFFormula Sig → Bool
  | .atom false (.action _ j) => j == i
  | .or a b => a.negGuard i || b.negGuard i
  | .allM _ _ body => body.negGuard i
  | .allT j body => j != i && body.negGuard i
  | _ => false

/-- Every time quantifier is guarded by an action atom at its variable: `∃ #i. φ` by a positive
one among `φ`'s conjuncts (`posGuard`), `∀ #i. φ` by a negative one among its disjuncts
(`negGuard`).  Time quantifiers range over all of `Nat` (`TraceFormula.evalT`); a guarded one
ranges only over the positions whose label has the guard's action. -/
def timeGuarded : NNFFormula Sig → Bool
  | .tt | .ff | .atom _ _ => true
  | .and a b | .or a b => a.timeGuarded && b.timeGuarded
  | .allM _ _ body | .exM _ _ body => body.timeGuarded
  | .allT i body => body.negGuard i && body.timeGuarded
  | .exT i body => body.posGuard i && body.timeGuarded

end NNFFormula

/-- **The bridge's side condition**: `φ` mentions no `KU` action, and its negation normal form is
time-guarded and closed (`NNFFormula.closed`: no free variable).  Such a formula sees only a
trace's `kuFreeLabels`, so holding on every trace and holding on every non-redundant trace are the
same for it, whatever the criteria. -/
def TraceFormula.bridgeableB (φ : TraceFormula Sig) : Bool :=
  !φ.mentionsKU && (φ.toNNF true).timeGuarded && (φ.toNNF true).closed

/-! ## Redundancy criteria -/

/-- **One redundancy criterion, on top of the earlier criteria `Pre`**: all a criterion's author
proves.  `eliminate` is its redundancy elimination, computable, so that witnesses and attacks can
be run through it.  From a valid trace meeting `Pre` it yields a valid trace (`valid`) that meets
the criterion (`establishes`) and still meets `Pre` (`preserves`: the composition obligation),
with the same labels once `KU` actions and silent steps are dropped (`labels`). -/
structure RedundancyStep (registry : GRuleRegistry Sig) (Pre : GDetailedTrace Sig → Prop) where
  /-- The traces the criterion keeps. -/
  criterion : GDetailedTrace Sig → Prop
  /-- The redundancy elimination. -/
  eliminate : GDetailedTrace Sig → GDetailedTrace Sig
  valid : ∀ dt, registry.ValidTrace dt → Pre dt → registry.ValidTrace (eliminate dt)
  establishes : ∀ dt, registry.ValidTrace dt → Pre dt → criterion (eliminate dt)
  preserves : ∀ dt, registry.ValidTrace dt → Pre dt → Pre (eliminate dt)
  labels : ∀ dt, registry.ValidTrace dt → Pre dt →
    (eliminate dt).kuFreeLabels = dt.kuFreeLabels

/-- **A model's redundancy criteria**: the traces they keep (`NonRedundant`, the conjunction of the
criteria), and their composed redundancy elimination with its specification.  Built from
`RedundancyCriteria.none` by `RedundancyCriteria.extend`.  The evidence the checker's reductions
and closers take from the criteria will be further fields, with defaults. -/
structure RedundancyCriteria (registry : GRuleRegistry Sig) where
  /-- The non-redundant traces. -/
  NonRedundant : GDetailedTrace Sig → Prop
  /-- The redundancy elimination. -/
  eliminate : GDetailedTrace Sig → GDetailedTrace Sig
  /-- It takes every valid trace to a valid, non-redundant one with the same labels once `KU`
  actions and silent steps are dropped. -/
  eliminate_spec : ∀ dt, registry.ValidTrace dt →
    registry.ValidTrace (eliminate dt) ∧ NonRedundant (eliminate dt) ∧
      (eliminate dt).kuFreeLabels = dt.kuFreeLabels

namespace RedundancyCriteria

variable {registry : GRuleRegistry Sig}

/-- **No criterion**: every trace is non-redundant, and elimination is the identity.  Sound for
every theory. -/
def none : RedundancyCriteria registry where
  NonRedundant _ := True
  eliminate := id
  eliminate_spec _ hv := ⟨hv, trivial, rfl⟩

/-- Add the criterion `S`.  Its elimination runs after the earlier ones, and keeps them
(`S.preserves`). -/
def extend (R : RedundancyCriteria registry) (S : RedundancyStep registry R.NonRedundant) :
    RedundancyCriteria registry where
  NonRedundant dt := R.NonRedundant dt ∧ S.criterion dt
  eliminate := S.eliminate ∘ R.eliminate
  eliminate_spec dt hv :=
    let ⟨hv₁, hn₁, hl₁⟩ := R.eliminate_spec dt hv
    ⟨S.valid _ hv₁ hn₁, ⟨S.preserves _ hv₁ hn₁, S.establishes _ hv₁ hn₁⟩,
      (S.labels _ hv₁ hn₁).trans hl₁⟩

end RedundancyCriteria

/-- **A model's redundancy criteria**, registered once.  The tactics refute a bridgeable lemma of a
registry with an instance over its non-redundant traces, and a statement over non-redundant traces
of the model (`ModuloTheory.HoldsNonRedundant`) refers to the instance's criteria.

The `tamarin_theory` frontend registers `RedundancyCriteria.none` for every model it generates; a
hand-built registry declares its own.  There is no default instance: which criteria a statement
refers to is always the model's explicit declaration. -/
class HasRedundancyCriteria (registry : GRuleRegistry Sig) where
  criteria : RedundancyCriteria registry

/-! ## The statements -/

/-- `all-traces φ` over the traces the criteria `R` keep. -/
def TraceFormula.HoldsNonRedundant (registry : GRuleRegistry Sig)
    (R : RedundancyCriteria registry) (φ : TraceFormula Sig) : Prop :=
  ∀ dt, registry.ValidTrace dt → R.NonRedundant dt →
    φ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- `exists-trace φ` over the traces the criteria `R` keep: a witness that is also
non-redundant. -/
def TraceFormula.SatNonRedundant (registry : GRuleRegistry Sig)
    (R : RedundancyCriteria registry) (φ : TraceFormula Sig) : Prop :=
  ∃ dt, registry.ValidTrace dt ∧ R.NonRedundant dt ∧
    φ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

section Statements

variable {registry : GRuleRegistry Sig} {R : RedundancyCriteria registry} {φ : TraceFormula Sig}

/-- `HoldsNonRedundant`, with the valid trace's two hypotheses apart, as the tactics introduce
them. -/
theorem TraceFormula.HoldsNonRedundant.intro
    (h : ∀ dt, registry.DetailedTraces dt → dt.FreshUnique → R.NonRedundant dt →
      φ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) :
    φ.HoldsNonRedundant registry R :=
  fun dt hv hn => h dt hv.1 hv.2 hn

/-- A property of every trace is a property of every non-redundant trace. -/
theorem TraceFormula.holdsNonRedundant_of_holds (h : φ.Holds registry) :
    φ.HoldsNonRedundant registry R :=
  fun dt hv _ => h dt hv.1 hv.2

/-- A non-redundant witness is a witness. -/
theorem TraceFormula.sat_of_satNonRedundant (h : φ.SatNonRedundant registry R) :
    φ.Sat registry :=
  let ⟨dt, hv, _, hφ⟩ := h
  ⟨dt, hv.1, hv.2, hφ⟩

/-- An attack on the non-redundant traces is an attack. -/
theorem TraceFormula.not_holds_of_not_holdsNonRedundant (h : ¬ φ.HoldsNonRedundant registry R) :
    ¬ φ.Holds registry :=
  fun hh => h (TraceFormula.holdsNonRedundant_of_holds hh)

/-- **The bridge, for criteria whose elimination changes no trace**: every valid trace already
meets them, so every formula holds on every trace exactly when it holds on every non-redundant
one.  Left to right is `holdsNonRedundant_of_holds`. -/
theorem RedundancyCriteria.holds_iff_of_eliminate_id (R : RedundancyCriteria registry)
    (h : ∀ dt, R.eliminate dt = dt) : φ.Holds registry ↔ φ.HoldsNonRedundant registry R := by
  refine ⟨TraceFormula.holdsNonRedundant_of_holds, fun hn dt htr hfu => hn dt ⟨htr, hfu⟩ ?_⟩
  have := (R.eliminate_spec dt ⟨htr, hfu⟩).2.1
  rwa [h] at this

/-- The same for witnesses.  Right to left is `sat_of_satNonRedundant`. -/
theorem RedundancyCriteria.sat_iff_of_eliminate_id (R : RedundancyCriteria registry)
    (h : ∀ dt, R.eliminate dt = dt) : φ.Sat registry ↔ φ.SatNonRedundant registry R := by
  refine ⟨fun ⟨dt, htr, hfu, hφ⟩ => ⟨dt, ⟨htr, hfu⟩, ?_, hφ⟩, TraceFormula.sat_of_satNonRedundant⟩
  have := (R.eliminate_spec dt ⟨htr, hfu⟩).2.1
  rwa [h] at this

/-- **The bridge for no criterion.** -/
theorem RedundancyCriteria.holds_iff_none :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry RedundancyCriteria.none :=
  RedundancyCriteria.none.holds_iff_of_eliminate_id fun _ => rfl

theorem RedundancyCriteria.sat_iff_none :
    φ.Sat registry ↔ φ.SatNonRedundant registry RedundancyCriteria.none :=
  RedundancyCriteria.none.sat_iff_of_eliminate_id fun _ => rfl

end Statements

/-! ## The statements over a model's criteria -/

namespace ModuloTheory

/-- **The all-traces statement over the model's non-redundant traces**: plain syntax for an
explicit statement over the criteria of the registry's `HasRedundancyCriteria` instance.  It
quantifies over normalized traces, as Tamarin states its conditions on normalized instances;
`[ModuloTheory registry]` fixes that the normalizer is the one faithful to the model's
equations. -/
abbrev HoldsNonRedundant (registry : GRuleRegistry Sig) [ModuloTheory registry]
    [H : HasRedundancyCriteria registry] (φ : TraceFormula Sig) : Prop :=
  TraceFormula.HoldsNonRedundant registry H.criteria φ

/-- **The exists-trace statement over the model's non-redundant traces.** -/
abbrev SatNonRedundant (registry : GRuleRegistry Sig) [ModuloTheory registry]
    [H : HasRedundancyCriteria registry] (φ : TraceFormula Sig) : Prop :=
  TraceFormula.SatNonRedundant registry H.criteria φ

variable {registry : GRuleRegistry Sig} [ModuloTheory registry] [H : HasRedundancyCriteria registry]
  {φ : TraceFormula Sig}

/-- A property of every trace is a property of every non-redundant trace. -/
theorem holdsNonRedundant_of_holds (h : Holds registry φ) : HoldsNonRedundant registry φ :=
  TraceFormula.holdsNonRedundant_of_holds ((holds_iff registry φ).mp h)

/-- A non-redundant witness is a witness. -/
theorem sat_of_satNonRedundant (h : SatNonRedundant registry φ) : Sat registry φ :=
  (sat_iff registry φ).mpr (TraceFormula.sat_of_satNonRedundant h)

/-- An attack on the non-redundant traces is an attack. -/
theorem not_holds_of_not_holdsNonRedundant (h : ¬ HoldsNonRedundant registry φ) :
    ¬ Holds registry φ :=
  fun hh => h (holdsNonRedundant_of_holds hh)

/-- **The bridge, from the statement of a lemma**, for a bridgeable formula and a model whose
criteria's elimination changes no trace.  The tactics rewrite a bridgeable lemma with it before
refuting it over non-redundant traces.

The side condition `_hb` is not needed while the elimination changes no trace.  It is part of the
statement because the bridge for criteria in general needs it: whoever applies the bridge
establishes it, here as there. -/
theorem holds_iff_holdsNonRedundant_of_eliminate_id (_hb : φ.bridgeableB = true)
    (h : ∀ dt, H.criteria.eliminate dt = dt) :
    Holds registry φ ↔ φ.HoldsNonRedundant registry H.criteria :=
  (holds_iff registry φ).trans (H.criteria.holds_iff_of_eliminate_id h)

/-- The bridge for witnesses, with the same side condition. -/
theorem sat_iff_satNonRedundant_of_eliminate_id (_hb : φ.bridgeableB = true)
    (h : ∀ dt, H.criteria.eliminate dt = dt) :
    Sat registry φ ↔ φ.SatNonRedundant registry H.criteria :=
  (sat_iff registry φ).trans (H.criteria.sat_iff_of_eliminate_id h)

end ModuloTheory

end TamaleanCore
