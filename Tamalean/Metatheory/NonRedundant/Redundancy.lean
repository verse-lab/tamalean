module

public import Tamalean.Metatheory.NonRedundant.GuardedInvarianceSound
public import Tamalean.Metatheory.Normalized.ModuloTheorySound
public import Tamalean.Metatheory.Normalized.ConstraintLanguageSound
public import Tamalean.Engine.Proof.Checker.LeafView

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
**redundancy elimination**, a fact, as in Tamarin, where it is a lemma: every valid trace meeting
the earlier criteria has a valid trace that also meets the new criterion.  An author proves
trace-level facts only, usually by a pass on traces (`RedundancyStep.Pass`): the pass keeps traces
valid, establishes the criterion, keeps the earlier criteria (the composition obligation), and
keeps the labels that are not `KU` actions, in order (`GDetailedTrace.kuFreeLabels`).  No formula
appears, and the criteria hold no function of traces: they compile whatever their proofs use.

For a *bridgeable* formula (`TraceFormula.bridgeableB`: no `KU` action, every time quantifier
guarded, as in Tamarin, closed) this is enough to make holding on every trace and holding on every
non-redundant trace the same, for all criteria (`RedundancyCriteria.holds_iff`, and
`RedundancyCriteria.sat_iff` for witnesses): such a formula sees only the labels an elimination
keeps (`TraceFormula.evalT_congr_kuFreeLabels`, CSF'12, Lemma 19).  The bridge serves both
directions.  A bridgeable lemma refuted over non-redundant traces holds on every trace; and a
witness or a counterexample on any trace has a non-redundant one
(`RedundancyCriteria.eliminate_witness`, `RedundancyCriteria.eliminate_counterexample`), which is
what a completeness argument over non-redundant traces needs to reach every trace.  The
criteria therefore only affect proof search: `certify` and the tactics that work by hand refute a
bridgeable lemma over non-redundant traces, where the checker can use what the criteria rule out
(`RedundancyChecker`), and `certify_all_traces` proves a lemma over every trace without them.
Soundness never depends on which criteria a model declares.

The three readings of a trace formula, each over its own set of traces (the *layers*):

1. **every trace, modulo the equations**: `ModuloTheory.Holds registry φ` (`TraceFormula.HoldsE`),
   over `E`-classes, with no normalizer in the statement.  A lemma written with `tamarinFormula`
   or read from a `.spthy` file states this of the model's textbook registry, whose attacker
   applies every function symbol, and a bridge of its own takes it to the registry
   (`Tamalean/Metatheory/Textbook/Layers.lean`).
2. **every normalized trace**: `TraceFormula.Holds`/`Sat`, the traces the checker computes with,
   equivalent to the first for every formula (`ModuloTheory.holds_iff`).
3. **every non-redundant trace**: `TraceFormula.HoldsNonRedundant`/`SatNonRedundant`, the
   normalized traces the criteria keep.  `ModuloTheory.HoldsNonRedundant`/`SatNonRedundant` state
   it over the model's own criteria.

A statement of the third kind is written by hand.  For a formula that is not bridgeable (one that
mentions `KU`, say) the readings can differ: the third is Tamarin's, and the one `certify` proves,
which refuses such a lemma stated over every trace; over every trace it is proved by
`certify_all_traces`.
-/

@[expose] public section

open Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Valid traces -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- The traces every statement quantifies over: valid, and fresh-unique. -/
abbrev GRuleRegistry.ValidTrace (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (dt : GDetailedTrace Sig) :
    Prop :=
  registry.DetailedTraces dt ∧ dt.FreshUnique

end Tamalean.Engine

namespace Tamalean.Metatheory
open Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-! ## Forbidden patterns

What a criterion rules out can close a branch of a refutation: a context that only a redundant
trace realizes is contradictory on the non-redundant ones.  A criterion states this as forbidden
patterns, which the checker over non-redundant traces consults at its leaves (`checkCloserR`).
`RedundancyPatterns.lean` builds them for the three criterion shapes. -/

/-- **A forbidden pattern**: a decidable property of a refutation context that no valid trace
meeting `NR` realizes.  `check` is evaluated by the kernel when a plan is checked, so it must be
computable and reduce well, as the checker's own closers do; `sound` is only type-checked.  It
is given a view of the leaf (`LeafView`), in which it may look up the nodes and the logged terms
at a slot: the checker gives it the context's own (`LeafView.of`), of which `sound` speaks, and
the search may give it another view of the same context.  It asks for a valid trace, on which a
realized context realizes its expansion (`Ctx.expand_holds`), which is what the patterns read,
and for `NR dt`: a criterion that needs another fact of valid traces for its patterns states that
fact as part of itself, where its elimination establishes it. -/
structure ForbiddenPattern (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (NR : GDetailedTrace Sig → Prop) where
  /-- The name reports give the pattern. -/
  name : String
  /-- Whether a context, with a view of it, has the pattern. -/
  check : Refutation.Checker.LeafView Sig → Refutation.Checker.Ctx Sig → Bool
  /-- No valid trace meeting `NR` realizes a context that has it, given its own view. -/
  sound : ∀ {dt : GDetailedTrace Sig}, registry.ValidTrace dt → NR dt → ∀ ctx,
    check (Refutation.Checker.LeafView.of ctx) ctx = true →
    Refutation.Checker.CtxRealized registry dt ctx → False

/-- A pattern forbidden on the traces meeting `NR` is forbidden on those meeting anything
stronger. -/
def ForbiddenPattern.weaken {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {NR NR' : GDetailedTrace Sig → Prop}
    (p : ForbiddenPattern registry NR) (h : ∀ dt, NR' dt → NR dt) : ForbiddenPattern registry NR'
    where
  name := p.name
  check := p.check
  sound hv hn := p.sound hv (h _ hn)

/-! ## Redundancy criteria -/

/-- **One redundancy criterion, on top of the earlier criteria `Pre`**: all a criterion's author
proves.  `eliminate` is its redundancy elimination, a fact: every valid trace meeting `Pre` has a
valid trace that meets the criterion and still meets `Pre` (the composition obligation), with the
same labels once `KU` actions and silent steps are dropped.  It may also contribute forbidden
patterns to the checker over non-redundant traces (`patterns`). -/
structure RedundancyStep (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (Pre : GDetailedTrace Sig → Prop) where
  /-- The traces the criterion keeps. -/
  criterion : GDetailedTrace Sig → Prop
  /-- The redundancy elimination. -/
  eliminate : ∀ dt, registry.ValidTrace dt → Pre dt → ∃ dt', registry.ValidTrace dt' ∧
    criterion dt' ∧ Pre dt' ∧ dt'.kuFreeLabels = dt.kuFreeLabels
  /-- Forbidden patterns: contexts no trace meeting `Pre` and the criterion realizes. -/
  patterns : List (ForbiddenPattern registry fun dt => Pre dt ∧ criterion dt) := []

/-- **A redundancy elimination as a pass on traces**: from a valid trace meeting `Pre`, a valid
trace (`valid`) that meets `criterion` (`establishes`) and still meets `Pre` (`preserves`), with
the same labels once `KU` actions and silent steps are dropped (`labels`).  It proves a step's
elimination (`Pass.exists`). -/
structure RedundancyStep.Pass (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (Pre criterion : GDetailedTrace Sig → Prop) where
  /-- The pass. -/
  eliminate : GDetailedTrace Sig → GDetailedTrace Sig
  valid : ∀ dt, registry.ValidTrace dt → Pre dt → registry.ValidTrace (eliminate dt)
  establishes : ∀ dt, registry.ValidTrace dt → Pre dt → criterion (eliminate dt)
  preserves : ∀ dt, registry.ValidTrace dt → Pre dt → Pre (eliminate dt)
  labels : ∀ dt, registry.ValidTrace dt → Pre dt →
    (eliminate dt).kuFreeLabels = dt.kuFreeLabels

/-- A pass proves the elimination. -/
theorem RedundancyStep.Pass.exists {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {Pre criterion : GDetailedTrace Sig → Prop} (P : RedundancyStep.Pass registry Pre criterion) :
    ∀ dt, registry.ValidTrace dt → Pre dt → ∃ dt', registry.ValidTrace dt' ∧
      criterion dt' ∧ Pre dt' ∧ dt'.kuFreeLabels = dt.kuFreeLabels :=
  fun dt hv hp => ⟨P.eliminate dt, P.valid dt hv hp, P.establishes dt hv hp,
    P.preserves dt hv hp, P.labels dt hv hp⟩

/-- **A model's redundancy criteria**: the traces they keep (`NonRedundant`, the conjunction of the
criteria), their composed redundancy elimination with its specification, and the forbidden
patterns they contribute to the checker over non-redundant traces.  Built from
`RedundancyCriteria.none` by `RedundancyCriteria.extend`.  The criteria know no checker: the
evidence the checker's reductions that need non-redundant traces take from them is the checker's
(`Refutation.Checker.ReductionEvidence`, a class indexed by the criteria). -/
structure RedundancyCriteria (registry : GRuleRegistry Sig) [RegistryCarrier registry] where
  /-- The non-redundant traces. -/
  NonRedundant : GDetailedTrace Sig → Prop
  /-- The redundancy elimination: every valid trace has a valid, non-redundant one with the same
  labels once `KU` actions and silent steps are dropped. -/
  eliminate : ∀ dt, registry.ValidTrace dt → ∃ dt', registry.ValidTrace dt' ∧
    NonRedundant dt' ∧ dt'.kuFreeLabels = dt.kuFreeLabels
  /-- Forbidden patterns: contexts no non-redundant trace realizes. -/
  patterns : List (ForbiddenPattern registry NonRedundant) := []

namespace RedundancyCriteria

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]

/-- **No criterion**: every trace is non-redundant, the trace itself is its elimination, and no
pattern is forbidden.  Sound for every theory. -/
def none : RedundancyCriteria registry where
  NonRedundant _ := True
  eliminate dt hv := ⟨dt, hv, trivial, rfl⟩

/-- Add the criterion `S`.  Its elimination comes after the earlier ones, and keeps them.  The
earlier patterns stay forbidden, since the traces kept only become fewer. -/
def extend (R : RedundancyCriteria registry) (S : RedundancyStep registry R.NonRedundant) :
    RedundancyCriteria registry where
  NonRedundant dt := R.NonRedundant dt ∧ S.criterion dt
  eliminate dt hv :=
    let ⟨_, hv₁, hn₁, hl₁⟩ := R.eliminate dt hv
    let ⟨dt₂, hv₂, he₂, hn₂, hl₂⟩ := S.eliminate _ hv₁ hn₁
    ⟨dt₂, hv₂, ⟨hn₂, he₂⟩, hl₂.trans hl₁⟩
  patterns := R.patterns.map (·.weaken fun _ h => h.1) ++ S.patterns

end RedundancyCriteria

/-- **A model's redundancy criteria**, registered once.  The tactics refute a bridgeable lemma of a
registry with an instance over its non-redundant traces, and a statement over non-redundant traces
of the model (`ModuloTheory.HoldsNonRedundant`) refers to the instance's criteria.

The `tamarin_theory` frontend registers the one set of built-in criteria for every model it
generates that passes its requirements (`Builtin.criteria`,
`RedundancyDeductionOrder.lean`; for a model over multiset union, one element out and union
elements with pairing, the merges and fresh names, `Builtin.unionCriteria`,
`RedundancyUnion.lean`), and none for a model
that fails them; a hand-built registry declares its own.  There is no default instance: which criteria a statement refers to is always the
model's explicit declaration. -/
class HasRedundancyCriteria (registry : GRuleRegistry Sig) [RegistryCarrier registry] where
  criteria : RedundancyCriteria registry

/-! ## The statements -/

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

/-- `all-traces φ` over the traces the criteria `R` keep. -/
def TraceFormula.HoldsNonRedundant (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (R : RedundancyCriteria registry) (φ : TraceFormula Sig) : Prop :=
  ∀ dt, registry.ValidTrace dt → R.NonRedundant dt →
    φ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

/-- `exists-trace φ` over the traces the criteria `R` keep: a witness that is also
non-redundant. -/
def TraceFormula.SatNonRedundant (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    (R : RedundancyCriteria registry) (φ : TraceFormula Sig) : Prop :=
  ∃ dt, registry.ValidTrace dt ∧ R.NonRedundant dt ∧
    φ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV

end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

end Tamalean.Metatheory

namespace Tamalean.Spec

open Tamalean.Metatheory Tamalean.Engine
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Statements
variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {R : RedundancyCriteria registry} {φ : TraceFormula Sig}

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

end Statements
end Tamalean.Spec

namespace Tamalean.Metatheory
open Tamalean.Engine

variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]
section Statements

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry]
    {R : RedundancyCriteria registry} {φ : TraceFormula Sig}

/-- **The bridge, for criteria every valid trace meets**: every formula holds on every trace
exactly when it holds on every non-redundant one.  Left to right is
`holdsNonRedundant_of_holds`. -/
theorem RedundancyCriteria.holds_iff_of_nonRedundant (R : RedundancyCriteria registry)
    (h : ∀ dt, registry.ValidTrace dt → R.NonRedundant dt) :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry R :=
  ⟨TraceFormula.holdsNonRedundant_of_holds, fun hn dt htr hfu => hn dt ⟨htr, hfu⟩ (h _ ⟨htr, hfu⟩)⟩

/-! ### The bridge, for all criteria

A redundancy elimination keeps a trace's `kuFreeLabels`, and a bridgeable formula reads nothing
else (`TraceFormula.evalT_congr_kuFreeLabels`).  So a valid trace has a valid, non-redundant trace
on which a bridgeable formula has the value it has on the trace itself, and the statements over
every trace and over the non-redundant traces agree.  No property of the criteria is used beyond
`eliminate`. -/

/-- **A witness has a non-redundant witness**: a valid trace that satisfies a bridgeable formula
has a valid, non-redundant trace that satisfies it. -/
theorem RedundancyCriteria.eliminate_witness (R : RedundancyCriteria registry)
    (hb : φ.bridgeableB = true) {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hφ : φ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) :
    ∃ dt', registry.ValidTrace dt' ∧ R.NonRedundant dt' ∧
      φ.evalT registry.theory dt' (TraceFormula.dummyTV Sig) TraceFormula.dummyIV :=
  let ⟨dt', hv', hn', hl⟩ := R.eliminate dt hv
  ⟨dt', hv', hn', (TraceFormula.evalT_congr_kuFreeLabels hb hl _ _ _).mpr hφ⟩

/-- **A counterexample has a non-redundant counterexample**: a valid trace that violates a
bridgeable formula has a valid, non-redundant trace that violates it. -/
theorem RedundancyCriteria.eliminate_counterexample (R : RedundancyCriteria registry)
    (hb : φ.bridgeableB = true) {dt : GDetailedTrace Sig} (hv : registry.ValidTrace dt)
    (hφ : ¬ φ.evalT registry.theory dt (TraceFormula.dummyTV Sig) TraceFormula.dummyIV) :
    ∃ dt', registry.ValidTrace dt' ∧ R.NonRedundant dt' ∧
      ¬ φ.evalT registry.theory dt' (TraceFormula.dummyTV Sig) TraceFormula.dummyIV :=
  let ⟨dt', hv', hn', hl⟩ := R.eliminate dt hv
  ⟨dt', hv', hn', fun h => hφ ((TraceFormula.evalT_congr_kuFreeLabels hb hl _ _ _).mp h)⟩

/-- **The bridge**: a bridgeable formula holds on every trace exactly when it holds on every
trace the criteria `R` keep, whatever they are.  Left to right is `holdsNonRedundant_of_holds`;
right to left takes a trace to a non-redundant one. -/
theorem RedundancyCriteria.holds_iff (R : RedundancyCriteria registry)
    (hb : φ.bridgeableB = true) : φ.Holds registry ↔ φ.HoldsNonRedundant registry R := by
  refine ⟨TraceFormula.holdsNonRedundant_of_holds, fun hn dt htr hfu => ?_⟩
  obtain ⟨dt', hv', hn', hl⟩ := R.eliminate dt ⟨htr, hfu⟩
  exact (TraceFormula.evalT_congr_kuFreeLabels hb hl _ _ _).mp (hn _ hv' hn')

/-- **The bridge for witnesses**: a bridgeable formula is satisfiable exactly when some trace the
criteria `R` keep satisfies it.  Right to left is `sat_of_satNonRedundant`; left to right is
`eliminate_witness`. -/
theorem RedundancyCriteria.sat_iff (R : RedundancyCriteria registry)
    (hb : φ.bridgeableB = true) : φ.Sat registry ↔ φ.SatNonRedundant registry R := by
  refine ⟨fun ⟨dt, htr, hfu, hφ⟩ => ?_, TraceFormula.sat_of_satNonRedundant⟩
  obtain ⟨dt', hv', hn', hφ'⟩ := R.eliminate_witness hb ⟨htr, hfu⟩ hφ
  exact ⟨dt', hv', hn', hφ'⟩

/-- **The bridge for attacks**: a bridgeable formula fails on some trace exactly when it fails on
some trace the criteria `R` keep. -/
theorem RedundancyCriteria.not_holds_iff (R : RedundancyCriteria registry)
    (hb : φ.bridgeableB = true) : ¬ φ.Holds registry ↔ ¬ φ.HoldsNonRedundant registry R :=
  not_congr (R.holds_iff hb)

/-- The same for an attack stated as a witness of the negation, which is bridgeable too
(`TraceFormula.bridgeableB_neg`). -/
theorem RedundancyCriteria.sat_neg_iff (R : RedundancyCriteria registry)
    (hb : φ.bridgeableB = true) : φ.neg.Sat registry ↔ φ.neg.SatNonRedundant registry R :=
  R.sat_iff (by rwa [TraceFormula.bridgeableB_neg])

/-- **The bridge for no criterion.** -/
theorem RedundancyCriteria.holds_iff_none :
    φ.Holds registry ↔ φ.HoldsNonRedundant registry RedundancyCriteria.none :=
  RedundancyCriteria.none.holds_iff_of_nonRedundant fun _ _ => trivial

end Statements

/-! ## The statements over a model's criteria -/

end Tamalean.Metatheory

namespace Tamalean.Engine
open Tamalean.Metatheory
variable {Sig : GProtocolSignature} [Destructors Sig.toGTermSignature]

namespace ModuloTheory

/-- **The all-traces statement over the model's non-redundant traces**: plain syntax for an
explicit statement over the criteria of the registry's `HasRedundancyCriteria` instance.  It
quantifies over normalized traces, as Tamarin states its conditions on normalized instances;
`[ModuloTheory registry]` fixes that the normalizer is the one faithful to the model's
equations. -/
abbrev HoldsNonRedundant (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry]
    [H : HasRedundancyCriteria registry] (φ : TraceFormula Sig) : Prop :=
  TraceFormula.HoldsNonRedundant registry H.criteria φ

/-- **The exists-trace statement over the model's non-redundant traces.** -/
abbrev SatNonRedundant (registry : GRuleRegistry Sig) [RegistryCarrier registry]
    [ModuloTheory registry] [LawfulCarrier registry]
    [H : HasRedundancyCriteria registry] (φ : TraceFormula Sig) : Prop :=
  TraceFormula.SatNonRedundant registry H.criteria φ

variable {registry : GRuleRegistry Sig} [RegistryCarrier registry] [ModuloTheory registry]
    [LawfulCarrier registry] [H : HasRedundancyCriteria registry]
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

/-- **The bridge, from the statement of a lemma**: a bridgeable lemma over every trace holds
exactly when its formula holds on every trace the model's criteria keep, whatever they are.  The
tactics rewrite a bridgeable lemma with it before refuting it over non-redundant traces. -/
theorem holds_iff_holdsNonRedundant (hb : φ.bridgeableB = true) :
    Holds registry φ ↔ φ.HoldsNonRedundant registry H.criteria :=
  (holds_iff registry φ).trans (H.criteria.holds_iff hb)

/-- **The bridge for witnesses, from the statement of a lemma**: a bridgeable exists-trace lemma
holds exactly when some trace the model's criteria keep satisfies its formula. -/
theorem sat_iff_satNonRedundant (hb : φ.bridgeableB = true) :
    Sat registry φ ↔ φ.SatNonRedundant registry H.criteria :=
  (sat_iff registry φ).trans (H.criteria.sat_iff hb)

/-- **The bridge for attacks, from the statement of a lemma**: a bridgeable lemma fails exactly
when its formula fails on some trace the model's criteria keep. -/
theorem not_holds_iff_not_holdsNonRedundant (hb : φ.bridgeableB = true) :
    ¬ Holds registry φ ↔ ¬ φ.HoldsNonRedundant registry H.criteria :=
  not_congr (holds_iff_holdsNonRedundant hb)

/-- **The bridge, from the statement of a lemma**, for a bridgeable formula and a model whose
criteria every valid trace meets: `holds_iff_holdsNonRedundant`, whose proof needs no invariance
argument here.

The side condition `_hb` is not needed while every valid trace meets the criteria.  It is part of
the statement because the bridge for criteria in general needs it: whoever applies the bridge
establishes it, here as there. -/
theorem holds_iff_holdsNonRedundant_of_nonRedundant (_hb : φ.bridgeableB = true)
    (h : ∀ dt, registry.ValidTrace dt → H.criteria.NonRedundant dt) :
    Holds registry φ ↔ φ.HoldsNonRedundant registry H.criteria :=
  (holds_iff registry φ).trans (H.criteria.holds_iff_of_nonRedundant h)

end ModuloTheory

end Tamalean.Engine
